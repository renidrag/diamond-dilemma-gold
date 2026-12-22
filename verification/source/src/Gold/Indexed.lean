import Gold.Faster

/- A faster evaluation of the same Boolean functions as Gold.Compact.
   All equations include inconsistent rows, unlisted corners, malformed
   certificates and arbitrary natural-number poses. -/
namespace Gold.Indexed
open Compact

structure State where
  row : Row
  bytes : ByteArray

-- 0 denotes a vacancy. Values 1..160 identify tiles. The escape 255
-- preserves the specification even for an out-of-range pose.
def empty : State := ⟨[], ByteArray.mk (Array.replicate 480 0)⟩

def put (b : ByteArray) (x : Seat) (p : Pose) : ByteArray :=
  let n := tile p
  if n < 160 then
    ((b.set! x.val (UInt8.ofNat (n+1))).set! (160+x.val) (UInt8.ofNat (p%6))).set! (320+n) 1
  else b.set! x.val 255

def insert (v : Lit) (t : State) : State := ⟨v::t.row,put t.bytes v.1 v.2⟩

def build : Row → State
  | [] => empty
  | v::r => insert v (build r)

def prepend (s : Row) (t : State) := s.foldr insert t

@[inline] def lookupPose (b : ByteArray) (r : Row) (x : Seat) : Option Pose :=
  let n := b[x.val]!.toNat
  if n = 0 then none
  else if n = 255 then claimed r x
  else some (6*(n-1)+b[160+x.val]!.toNat)

@[inline] def look (t : State) (x : Seat) := lookupPose t.bytes t.row x

@[simp] theorem row_build (r : Row) : (build r).row = r := by
  induction r <;> simp [build,empty,insert, *]

@[simp] theorem prepend_build (r s : Row) : prepend s (build r) = build (s ++ r) := by
  induction s with
  | nil => rfl
  | cons v s ih => change insert v (prepend s (build r)) = _; rw [ih]; rfl

@[simp] theorem size_build (r : Row) : (build r).bytes.size = 480 := by
  induction r with
  | nil => change (Array.replicate 480 (0:UInt8)).size = 480; simp
  | cons v r ih => simp only [build,insert,put]; split <;> simp [ih]

theorem nil_get (i : Nat) (h : i < 480) : empty.bytes[i]! = 0 := by
  rw [getElem!_pos _ _ (by change i < (Array.replicate 480 (0:UInt8)).size; simpa)]
  change (Array.replicate 480 (0:UInt8))[i]'(by simpa) = 0
  simp

theorem look_put (b : ByteArray) (r : Row) (x y : Seat) (p : Pose)
    (size : b.size = 480) :
    lookupPose (put b x p) ((x,p)::r) y =
    if x = y then some p else lookupPose b r y := by
  have hx := x.isLt
  have hy := y.isLt
  have xy : x.val ≠ 160+y.val := by omega
  have yx : 160+x.val ≠ y.val := by omega
  have ty : 320+tile p ≠ y.val := Nat.ne_of_gt (Nat.lt_of_lt_of_le (show y.val < 320 by omega) (Nat.le_add_right _ _))
  have ty' : 320+tile p ≠ 160+y.val := Nat.ne_of_gt (Nat.lt_of_lt_of_le (show 160+y.val < 320 by omega) (Nat.le_add_right _ _))
  by_cases h : tile p < 160
  · have c : (UInt8.ofNat (tile p+1)).toNat = tile p+1 :=
      UInt8.toNat_ofNat_of_lt' (Nat.lt_of_le_of_lt (Nat.succ_le_of_lt h) (by decide))
    have m : (UInt8.ofNat (p%6)).toNat = p%6 :=
      UInt8.toNat_ofNat_of_lt' (Nat.lt_trans (Nat.mod_lt _ (by decide)) (by decide))
    simp only [lookupPose,put,h,ite_true,ByteArray.getElem!_set!_ne _ _ _ _ ty,
      ByteArray.getElem!_set!_ne _ _ _ _ ty', ByteArray.getElem!_set!_ne _ _ _ _ yx]
    by_cases eq : x = y
    · subst y
      have small : x.val < b.size := by omega
      have mid : 160+x.val < (b.set! x.val (UInt8.ofNat (tile p+1))).size := by
        rw [ByteArray.size_set!]; omega
      rw [ByteArray.getElem!_set!_self _ _ _ small,c,
          ByteArray.getElem!_set!_self _ _ _ mid,m]
      simp [tile,Nat.div_add_mod,claimed]
    · have nv : x.val ≠ y.val := fun e => eq (Fin.ext e)
      have nm : 160+x.val ≠ 160+y.val := by omega
      simp only [eq,ite_false,ByteArray.getElem!_set!_ne _ _ _ _ nv,
        ByteArray.getElem!_set!_ne _ _ _ _ nm, ByteArray.getElem!_set!_ne _ _ _ _ xy,
        claimed,List.lookup_cons,beq_eq_false_iff_ne.mpr (Ne.symm eq)]
  · simp only [lookupPose,put,h,ite_false]
    by_cases eq : x = y
    · subst y
      rw [ByteArray.getElem!_set!_self _ _ _ (by omega)]
      simp [claimed]
    · have nv : x.val ≠ y.val := fun e => eq (Fin.ext e)
      simp only [eq,ite_false,ByteArray.getElem!_set!_ne _ _ _ _ nv,
        ByteArray.getElem!_set!_ne _ _ _ _ xy, claimed,List.lookup_cons,
        beq_eq_false_iff_ne.mpr (Ne.symm eq)]

theorem look_build (r : Row) : look (build r) = claimed r := by
  funext x
  induction r with
  | nil => simp [look,lookupPose,build,nil_get x.val (by omega),claimed]
  | cons v r ih =>
    rcases v with ⟨y,p⟩
    simp only [look,build,insert,look_put _ _ _ _ _ (size_build r)]
    change (if y = x then some p else look (build r) x) = _
    rw [ih]
    by_cases eq : x = y
    · subst y; simp [claimed]
    · simp [Ne.symm eq,claimed,List.lookup_cons,beq_eq_false_iff_ne.mpr eq]

@[inline] def spent (t : State) (a : Nat) (_lt : a < 160) :=
  t.bytes[320+a]! == 1

theorem used_build (r : Row) (a : Nat) (lt : a < 160) :
    spent (build r) a lt = r.any (fun v => tile v.2 == a) := by
  induction r with
  | nil => rw [build,spent,nil_get _ (by omega)]; rfl
  | cons v r ih =>
    unfold spent at *
    have ne : v.1.val ≠ 320+a := by omega
    have mid : 160+v.1.val ≠ 320+a := by omega
    by_cases h : tile v.2 < 160
    · by_cases eq : tile v.2 = a
      · simp [build,insert,put,eq,lt,show 320+a < 480 by omega]
      · have diff : 320+tile v.2 ≠ 320+a := fun e => eq (Nat.add_left_cancel e)
        simp only [build,insert,put,h,ite_true,ByteArray.getElem!_set!_ne _ _ _ _ diff,
          ByteArray.getElem!_set!_ne _ _ _ _ mid,ByteArray.getElem!_set!_ne _ _ _ _ ne,
          ih,List.any_cons,beq_eq_false_iff_ne.mpr eq,Bool.false_or]
    · have diff : tile v.2 ≠ a := fun e => h (e.symm ▸ lt)
      simp [build,insert,put,h,diff,ByteArray.getElem!_set!_ne _ _ _ _ ne,ih]

-- Fall back to the original test on an already occupied seat. This
-- preserves even the behaviour of duplicate or inconsistent inputs.
@[inline] def can (t : State) (v : Lit) : Bool :=
  match look t v.1 with
  | some p => v.2 == p && t.row.all (compatible v)
  | none =>
    if h : tile v.2 < 160 then !(spent t (tile v.2) h)
    else t.row.all (compatible v)

theorem free_iff (r : Row) (v : Lit) (h : claimed r v.1 = none) :
    (!(r.any (fun w => tile w.2 == tile v.2))) = r.all (compatible v) := by
  have free := List.lookup_eq_none_iff.mp h
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.not_eq_true',List.any_eq_false,List.all_eq_true]
  apply forall_congr'
  intro w
  apply forall_congr'
  intro hw
  have diff : v.1 ≠ w.1 := bne_iff_ne.mp (free _ hw)
  simp only [compatible,diff,ite_false,beq_iff_eq,decide_eq_true_eq]; exact ne_comm

@[simp] theorem can_build (r : Row) (v : Lit) :
    can (build r) v = r.all (compatible v) := by
  simp only [can,look_build,row_build]
  cases h : claimed r v.1 with
  | none =>
    by_cases sm : tile v.2 < 160
    · simp only [sm,dite_true,used_build,free_iff r v h]
    · simp [sm]
  | some p =>
    by_cases eq : v.2 = p
    · simp [eq]
    · obtain ⟨l,tail,h',_⟩ := List.lookup_eq_some_iff.mp h
      have bad : r.all (compatible v) = false :=
        List.all_eq_false.mpr ⟨(v.1,p),by simp [h'],by simp [compatible,eq]⟩
      simp [bad]

@[inline] def clean (a : Tables) (t : State) (x : Seat) (p : Pose) : Bool :=
  can t (x,p) && [0,1,2].all fun j =>
    let y := neighbour x j
    match look t y with
    | none => true
    | some q => fastFit a x p y q

def contact (a : Tables) (t : State) (x : Seat) (j : Nat) : Option (List Pose) := do
  let y := neighbour x j
  let q ← look t y
  let i ← toward y x
  let s ← toward x y
  return (choices a x s (edge y q i)).filter (clean a t x)

theorem contact_build (d : Catalogue) (r : Row) (x : Seat) (j : Nat) :
    contact (prepare d) (build r) x j = LocalTree.contact d r x j := by
  have h : clean (prepare d) (build r) x = LocalTree.clean d r x := by
    funext p
    simp only [clean,LocalTree.clean,look_build,can_build,fit_eq]
    rfl
  simp only [contact,LocalTree.contact,look_build,h,edge_eq,choices_eq]

def split (a : Tables) (t : State) (x : Seat) : Option Group := do
  if !(look t x).isNone then return ← none
  let ps ← match contact a t x 0 with
    | some ps => some ps
    | none => match contact a t x 1 with
      | some ps => some ps
      | none => contact a t x 2
  return (ps.mergeSort (fun p q => edge x p 0 ≤ edge x q 0)).map fun p => [(x,p)]

@[simp] theorem split_build (d : Catalogue) (r : Row) (x : Seat) :
    split (prepare d) (build r) x = splitAtSeat d r x := by
  unfold split splitAtSeat LocalTree.options LocalTree.vacant
  simp only [contact_build,look_build,edge_eq]
  cases claimed r x
  · cases LocalTree.contact d r x 0 with
    | some ps => rfl
    | none =>
      cases LocalTree.contact d r x 1 with
      | some ps => rfl
      | none => cases LocalTree.contact d r x 2 <;> rfl
  · rfl

def corner (a : Tables) (t : State) (x : Seat) (j : Nat) : Option Group :=
  match look t x, look t (leftSeat x j), look t (rightSeat x j) with
  | some p,some u,some v => fastFan a x p j u v
  | _,_,_ => none

@[simp] theorem corner_build (d : Catalogue) (r : Row) (x : Seat) (j : Nat) :
    corner (prepare d) (build r) x j = splitAtFan d r x j := by
  simp only [corner,splitAtFan,look_build,fan_eq]
  rfl

def stars (a : Tables) (t : State) (v : Lit) : Bool :=
  star a (look t) v.1 v.2 && [0,1,2].all fun j =>
    let y := neighbour v.1 j
    match look t y with
    | none => true
    | some p => star a (look t) y p

theorem compat_refl (x : Lit) : compatible x x = true := by simp [compatible]

theorem compat_symm (x y : Lit) : compatible x y = compatible y x := by
  by_cases h : x.1 = y.1
  · simp only [compatible,h,ite_true,eq_comm (a := x.2) (b := y.2)]
  · simp only [compatible,h,Ne.symm h,ite_false,ne_comm (a := tile x.2) (b := tile y.2)]

-- A pairwise check is exactly the square compatibility matrix, including
-- repeated identical literals. The diagonal is always true.
def together : Row → Bool
  | [] => true
  | v::s => s.all (compatible v) && together s

theorem together_eq (s : Row) : together s = Projection.joined s s := by
  induction s with
  | nil => rfl
  | cons v s ih =>
    rw [together,ih]
    apply Bool.eq_iff_iff.mpr
    simp only [Projection.joined,List.all_eq_true,Bool.and_eq_true,List.mem_cons]
    constructor
    · rintro ⟨hv,hs⟩ x (rfl | hx) y (rfl | hy)
      · exact compat_refl _
      · exact hv _ hy
      · rw [compat_symm]; exact hv _ hx
      · exact hs _ hx _ hy
    · intro h
      exact ⟨fun y hy => h _ (.inl rfl) _ (.inr hy),
        fun x hx y hy => h _ (.inr hx) _ (.inr hy)⟩

@[inline] def afterJoin (a : Tables) (q : Query) (t : State) (s : Row) :=
  let new := s.filter fun v => (look t v.1).isNone
  if new.all (Compact.permits q) then
    let next := prepend new t
    if new.all (stars a next) then some next else none
  else none

def tryFresh (a : Tables) (q : Query) (t : State) (s : Row) :=
  if together s then afterJoin a q t s else none

theorem tryFresh_eq (a : Tables) (q : Query) (t : State) (s : Row) :
    tryFresh a q t s =
    if Projection.joined s s then
      let new := s.filter fun v => (look t v.1).isNone
      let next := prepend new t
      if new.all (Compact.permits q) && new.all (stars a next) then some next else none
    else none := by
  simp only [tryFresh,afterJoin,together_eq]
  cases Projection.joined s s <;>
    cases (s.filter fun v => (look t v.1).isNone).all (Compact.permits q) <;> rfl

def grow (a : Tables) (q : Query) (t : State) (s : Row) : Option State :=
  if s.all (can t) && Projection.joined s s then
    let new := s.filter fun v => (look t v.1).isNone
    let next := prepend new t
    if new.all (Compact.permits q) && new.all (stars a next) then some next else none
  else none

theorem grow_build (d : Catalogue) (q : Query) (r s : Row) :
    grow (prepare d) q (build r) s = (extend d q r s).map build := by
  have h : can (build r) = fun v => r.all (compatible v) := funext (can_build r)
  have k (xs : Row) : stars (prepare d) (build xs) = Compact.supported d xs := by
    funext v
    simp only [stars,Compact.supported,look_build,star_eq]
    rfl
  simp only [grow,extend,apply_ite (Option.map build), Option.map_some, Option.map_none]
  simp only [Projection.joined,h,k,look_build,prepend_build,LocalTree.vacant]
  rfl

-- Stream the extensions. A failed child halts the entire check.
def siblings (a : Tables) (q : Query) (t : State)
    (f : State → Nat → Nat) : Group → Nat → Nat
  | [],k => k
  | s::ss,k =>
    match grow a q t s with
    | none => siblings a q t f ss k
    | some u =>
      let j := f u k
      if j == 0 then 0 else siblings a q t f ss j

def branch (a : Tables) (q : Query) (t : State) (g : Option Group)
    (f : State → Nat → Nat) (k : Nat) : Nat :=
  match g with
  | none => 0
  | some ss => siblings a q t f ss k

theorem branch_build (d : Catalogue) (q : Query) (r : Row) (g : Option Group)
    (f : State → Nat → Nat) (c : Row → Nat → Nat)
    (ih : ∀ t k, f (build t) k = c t k) (k : Nat) :
    branch (prepare d) q (build r) g f k = expand d q r g c k := by
  cases g with
  | none => rfl
  | some ss =>
    change siblings (prepare d) q (build r) f ss k = eachRow c (ss.filterMap (extend d q r)) k
    induction ss generalizing k with
    | nil => rfl
    | cons s ss step =>
      cases h : extend d q r s <;>
        simp only [siblings,grow_build,List.filterMap_cons,h,Option.map_some,Option.map_none,
          eachRow,ih,step]

-- Inspect a corner while decoding. As soon as a literal conflicts,
-- stop decoding that alternative. No later sibling is skipped.
def decodeIf (t : State) : Shape → List Nat → Option Row
  | [],_ => some []
  | _::_,[] => some []
  | (x,i)::shape,e::path =>
    let p := orient x i e
    if can t (x,p) then
      match decodeIf t shape path with
      | some s => some ((x,p)::s)
      | none => none
    else none

theorem decodeIf_eq (t : State) (shape : Shape) (path : List Nat) :
    decodeIf t shape path =
      if (decode shape path).all (can t) then some (decode shape path) else none := by
  induction shape generalizing path with
  | nil => rfl
  | cons w shape ih =>
    rcases w with ⟨x,i⟩
    cases path with
    | nil => rfl
    | cons e path =>
      have eq : decode ((x,i)::shape) (e::path) = (x,orient x i e)::decode shape path := rfl
      rw [eq,decodeIf,ih,List.all_cons]
      cases can t (x,orient x i e) <;> cases (decode shape path).all (can t) <;> rfl

def tryPath (a : Tables) (q : Query) (t : State) (shape : Shape) (path : List Nat) :=
  match decodeIf t shape path with
  | none => none
  | some s => tryFresh a q t s

theorem tryPath_eq (a : Tables) (q : Query) (t : State) (shape : Shape) (path : List Nat) :
    tryPath a q t shape path = grow a q t (decode shape path) := by
  rw [tryPath,decodeIf_eq]
  by_cases h : (decode shape path).all (can t) = true
  · simp only [h,ite_true,tryFresh_eq,grow,Bool.true_and]
  · simp [h,grow]

def pathsLoop (a : Tables) (q : Query) (t : State) (shape : Shape)
    (f : State → Nat → Nat) : List (List Nat) → Nat → Nat
  | [],k => k
  | p::ps,k =>
    match tryPath a q t shape p with
    | none => pathsLoop a q t shape f ps k
    | some u =>
      let j := f u k
      if j == 0 then 0 else pathsLoop a q t shape f ps j

theorem pathsLoop_eq (a : Tables) (q : Query) (t : State) (shape : Shape)
    (f : State → Nat → Nat) (ps : List (List Nat)) (k : Nat) :
    pathsLoop a q t shape f ps k = siblings a q t f (ps.map (decode shape)) k := by
  induction ps generalizing k with
  | nil => rfl
  | cons p ps ih =>
    simp only [pathsLoop,List.map_cons,siblings,tryPath_eq,ih]

def cornerLoop (a : Tables) (q : Query) (t : State) (x : Seat) (j : Nat)
    (f : State → Nat → Nat) (k : Nat) : Nat :=
  match look t x,look t (leftSeat x j),look t (rightSeat x j) with
  | some p,some u,some v =>
    match menu a x p j u v with
    | none => 0
    | some ps => pathsLoop a q t (gap x j) f ps k
  | _,_,_ => 0

theorem cornerLoop_eq (a : Tables) (q : Query) (t : State) (x : Seat) (j : Nat)
    (f : State → Nat → Nat) (k : Nat) :
    cornerLoop a q t x j f k = branch a q t (corner a t x j) f k := by
  simp only [cornerLoop,corner,fastFan]
  cases look t x <;> cases look t (leftSeat x j) <;>
    cases look t (rightSeat x j) <;> try rfl
  rename_i p u v
  simp only
  cases menu a x p j u v with
  | none => rfl
  | some ps => exact pathsLoop_eq a q t _ f _ k

def visit (a : Tables) (q : Query) (data : ByteArray) : Nat → State → Nat → Nat
  | 0,_,_ => 0
  | n+1,t,k =>
    let op := LocalTree.read data k
    if h : op < 160 then
      branch a q t (split a t ⟨op,h⟩) (visit a q data n) (k+1)
    else
      let id := LocalTree.read data (k+1)
      if hy : id < 160 then
        let y : Seat := ⟨id,hy⟩
        if op < 193 then
          if closedAt a.d (look t) 5280 y (op-160) && allSeats.any (fun x => (look t x).isNone)
          then k+2 else 0
        else if op < 196 then
          cornerLoop a q t y (op-193) (visit a q data n) (k+2)
        else 0
      else 0

theorem visit_build (d : Catalogue) (q : Query) (data : ByteArray)
    (fuel : Nat) (r : Row) (k : Nat) :
    visit (prepare d) q data fuel (build r) k = Compact.visit d q data fuel r k := by
  induction fuel generalizing r k with
  | zero => rfl
  | succ n ih =>
    have b := fun r g => branch_build d q r g _ _ ih
    simp only [visit,Compact.visit,cornerLoop_eq,split_build,corner_build,b,look_build]
    rfl

def accept (a : Tables) (r : Row) (q : Query) (data : ByteArray) :=
  data.size != 0 && visit a q data 161 (build r) 0 == data.size

theorem accept_eq (d : Catalogue) : accept (prepare d) = Compact.accept d := by
  funext r q data
  simp only [accept,Compact.accept,visit_build]

def run (a : Tables) : List Event → Group → Group → Bool
  | [],todo,exits => todo.isEmpty && exits.isEmpty
  | _::_,[],_ => false
  | .emit::_,_::_,[] => false
  | .emit::es,r::rs,out::outs => decide (r = out) && run a es rs outs
  | .split q data::es,r::rs,exits =>
    LocalTree.vacant r q.seat && decide q.kept.Nodup && accept a r q data &&
      run a es (children r q ++ rs) exits

theorem run_eq (d : Catalogue) : run (prepare d) = Compact.run d := by
  funext events todo exits
  induction events generalizing todo exits with
  | nil => rfl
  | cons e es ih =>
    cases todo <;> cases exits <;> cases e <;>
      simp only [run, Compact.run, accept_eq, ih]

#print axioms accept_eq
#print axioms run_eq

-- Transfer the original theorems. These use the same accepted bytes
-- and the same physical audit. There is no assumption about the proposer.
variable {b : Board} {d : Catalogue} {r : Row} {q : Query}
  {gs : List Transport.Map} {ss : List Recovery.Layer} {data : ByteArray}

theorem checked_coverage (answer : Line.Answer d b) (pass : Ground.audit d gs ss = true)
    (hr : Holds b r) (accepted : accept (prepare d) r q data = true) :
    b q.seat ∈ q.kept := by
  rw [accept_eq] at accepted
  exact Compact.coverage answer pass hr accepted

theorem checked_job (answer : Line.Answer d b) (pass : Ground.audit d gs ss = true)
    (hr : Holds b r) {events : List Event} {exits : Group}
    (yes : run (prepare d) events [r] exits = true) : Covers b exits := by
  rw [run_eq] at yes
  exact Compact.job_covers answer pass hr yes

theorem checked_closed (answer : Line.Answer d b) (pass : Ground.audit d gs ss = true)
    {events : List Event} (yes : run (prepare d) events [r] [] = true) : ¬ Holds b r := by
  rw [run_eq] at yes
  exact Compact.closed_job answer pass yes

#print axioms checked_coverage
#print axioms checked_job
#print axioms checked_closed

end Gold.Indexed
