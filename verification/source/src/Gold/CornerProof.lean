import Gold.Indexed

/- Offline schedule80 corner reader. The final two function equalities
   relate the actual single-claim and whole-job entry points to the
   indexed reader. Every finite table is built from the same physical
   catalogue or the same geometry. The original byte format is unchanged. -/
namespace Gold.CornerGate
open Indexed Compact

abbrev Path := List Nat
abbrev Paths := List Path

-- A side in a decoded path recovers its exact physical edge.
theorem incoming (x : Seat) (j e : Nat) : edge x (orient x j e) j = e := by
  rw [edge_eq, orient_eq]
  have h : hand x < 2 := Nat.mod_lt _ (by decide)
  have h' : hand x = 0 ∨ hand x = 1 := by omega
  unfold side facePose direction
  rcases h' with hx|hx <;> simp [hx] <;> omega

theorem piece (x : Seat) (j e : Nat) : tile (orient x j e) = e / 3 := by
  rw [orient_eq]
  have h : hand x < 2 := Nat.mod_lt _ (by decide)
  have aux (u v w : Nat) (hw : w < 2) : (6*u+2*(v%3)+w)/6 = u := by omega
  exact aux _ _ _ h

end Gold.CornerGate

namespace Gold.CornerReader
open Compact Indexed

abbrev Callback := State → Nat → Nat
abbrev Handler := Query → State → Seat → Nat → Callback → Nat → Nat

end Gold.CornerReader

/- Consistency of the board is established once and preserved down all
   accepted extensions. Only then may an occupied seat answer in O(1). -/
namespace Gold.CornerValid
open Indexed Compact CornerGate
open CornerReader (Callback Handler)

def Valid (t : State) : Prop :=
  ∃ r, t = build r ∧ Projection.joined r r = true

theorem extend_joined (r s w : Row) (hr : Projection.joined r r = true)
    (hs : Projection.joined s s = true) (cross : Projection.joined s r = true)
    (hw : ∀ v ∈ w, v ∈ s) : Projection.joined (w++r) (w++r) = true := by
  simp only [Projection.joined,List.all_eq_true,List.mem_append] at *
  intro a ha b hb
  rcases ha with ha|ha <;> rcases hb with hb|hb
  · exact hs a (hw a ha) b (hw b hb)
  · exact cross a (hw a ha) b hb
  · rw [compat_symm]; exact cross b (hw b hb) a ha
  · exact hr a ha b hb

theorem grow_valid (a : Tables) (q : Query) {t u : State} (s : Row)
    (ht : Valid t) (h : grow a q t s = some u) : Valid u := by
  obtain ⟨r,rfl,hr⟩ := ht
  unfold grow at h
  split at h
  · rename_i good
    simp only [Bool.and_eq_true] at good
    have cross : Projection.joined s r = true := by
      simpa only [Projection.joined,List.all_eq_true,can_build] using good.1
    dsimp only at h
    split at h <;> try contradiction
    simp only [Option.some.injEq,prepend_build] at h
    subst u
    exact ⟨_,rfl,extend_joined r s _ hr good.2 cross (fun v hv => (List.mem_filter.mp hv).1)⟩
  · contradiction

/-- A constant-time occupied lookup. Unbounded poses keep the original
    behaviour of the compact function. -/
@[inline] def live (t : State) (v : Lit) : Bool :=
  match look t v.1 with
  | some p => v.2 == p
  | none =>
    if h : tile v.2 < 160 then !(spent t (tile v.2) h)
    else t.row.all (compatible v)

theorem live_eq {t : State} (ht : Valid t) (v : Lit) : live t v = can t v := by
  obtain ⟨r,rfl,hr⟩ := ht
  rcases v with ⟨x,u⟩
  simp only [live,can,look_build,row_build]
  cases h : claimed r x with
  | none => rfl
  | some p =>
    by_cases hu : u = p
    · subst u
      have member : (x,p) ∈ r := by
        obtain ⟨l,tail,e,_⟩ := List.lookup_eq_some_iff.mp h
        rw [e]; simp
      have compatibleAll := List.all_eq_true.mp hr (x,p) member
      simp [compatibleAll]
    · simp [hu]

theorem siblings_eq (a : Tables) (q : Query) {t : State} (ht : Valid t)
    (f g : Callback) (hyp : ∀ u, Valid u → ∀ k, f u k = g u k)
    (ss : Group) (k : Nat) : siblings a q t f ss k = siblings a q t g ss k := by
  induction ss generalizing k with
  | nil => rfl
  | cons s ss ih =>
    cases e : grow a q t s with
    | none => simp only [siblings,e,ih]
    | some u => simp only [siblings,e,ih,hyp u (grow_valid a q s ht e)]

theorem branch_eq (a : Tables) (q : Query) {t : State} (ht : Valid t)
    (f g : Callback) (hyp : ∀ u, Valid u → ∀ k, f u k = g u k)
    (m : Option Group) (k : Nat) : branch a q t m f k = branch a q t m g k := by
  cases m with
  | none => rfl
  | some rows => exact siblings_eq a q ht f g hyp rows k

theorem loop_eq (a : Tables) (q : Query) {t : State} (ht : Valid t)
    (f g : Callback) (hyp : ∀ u, Valid u → ∀ k, f u k = g u k) (x : Seat) (j k : Nat) :
    cornerLoop a q t x j f k = cornerLoop a q t x j g k := by
  rw [cornerLoop_eq,cornerLoop_eq]
  exact branch_eq a q ht f g hyp _ _

end Gold.CornerValid

/- Prove equivalence on consistent states, with the indexed computation
   as fallback at an inconsistent initial row. -/
namespace Gold.CornerChecked
open Indexed Compact CornerGate CornerValid
open CornerReader (Callback Handler)

structure Reader (d : Catalogue) where
  base : Indexed.Tables
  correct : base = Indexed.prepare d
  handle : Handler
  valid : ∀ q t, Valid t → handle q t = Indexed.cornerLoop base q t

variable {d : Catalogue}

def visit (a : Reader d) (q : Query) (data : ByteArray) : Nat → State → Nat → Nat
  | 0,_,_ => 0
  | n+1,t,k =>
    let op := LocalTree.read data k
    if h : op < 160 then
      branch a.base q t (split a.base t ⟨op,h⟩) (visit a q data n) (k+1)
    else
      let id := LocalTree.read data (k+1)
      if hy : id < 160 then
        let y : Seat := ⟨id,hy⟩
        if op < 193 then
          if closedAt a.base.d (look t) 5280 y (op-160) && allSeats.any (fun x => (look t x).isNone)
          then k+2 else 0
        else if op < 196 then
          a.handle q t y (op-193) (visit a q data n) (k+2)
        else 0
      else 0

theorem visit_eq (a : Reader d) (q : Query) (data : ByteArray) (fuel : Nat)
    (t : State) (ht : Valid t) (k : Nat) :
    visit a q data fuel t k = Indexed.visit a.base q data fuel t k := by
  induction fuel generalizing t k with
  | zero => rfl
  | succ n ih =>
    have b := branch_eq a.base q ht _ _ ih
    have c := loop_eq a.base q ht _ _ ih
    simp only [visit,Indexed.visit,a.valid q t ht,b,c]

def accept (a : Reader d) (r : Row) (q : Query) (data : ByteArray) : Bool :=
  if together r then data.size != 0 && visit a q data 161 (build r) 0 == data.size
  else Indexed.accept a.base r q data

theorem accept_indexed (a : Reader d) : accept a = Indexed.accept (Indexed.prepare d) := by
  funext r q data
  unfold accept
  split
  · rename_i h
    have v : Valid (build r) := ⟨r,rfl,by rwa [←together_eq]⟩
    rw [visit_eq _ _ _ _ _ v,a.correct]; rfl
  · rw [a.correct]

def run (a : Reader d) : List Event → Group → Group → Bool
  | [],todo,exits => todo.isEmpty && exits.isEmpty
  | _::_,[],_ => false
  | .emit::_,_::_,[] => false
  | .emit::es,r::rs,out::outs => decide (r = out) && run a es rs outs
  | .split q data::es,r::rs,exits =>
    LocalTree.vacant r q.seat && decide q.kept.Nodup && accept a r q data &&
      run a es (children r q ++ rs) exits

theorem run_indexed (a : Reader d) : run a = Indexed.run (Indexed.prepare d) := by
  funext events todo exits
  induction events generalizing todo exits with
  | nil => rfl
  | cons e es ih =>
    cases todo <;> cases exits <;> cases e <;>
      simp only [run,Indexed.run,accept_indexed,ih]

theorem accept_eq (a : Reader d) : accept a = Compact.accept d :=
  (accept_indexed a).trans (Indexed.accept_eq d)
theorem run_eq (a : Reader d) : run a = Compact.run d :=
  (run_indexed a).trans (Indexed.run_eq d)

variable {b : Board} {r : Row} {q : Query}
  {gs : List Transport.Map} {ss : List Recovery.Layer} {data : ByteArray}

theorem checked_coverage (a : Reader d) (answer : Line.Answer d b)
    (pass : Ground.audit d gs ss = true) (hr : Holds b r)
    (accepted : accept a r q data = true) : b q.seat ∈ q.kept := by
  rw [accept_eq] at accepted
  exact Compact.coverage answer pass hr accepted

theorem checked_job (a : Reader d) (answer : Line.Answer d b)
    (pass : Ground.audit d gs ss = true) (hr : Holds b r)
    {events : List Event} {exits : Group}
    (yes : run a events [r] exits = true) : Covers b exits := by
  rw [run_eq] at yes
  exact Compact.job_covers answer pass hr yes

theorem checked_closed (a : Reader d) (answer : Line.Answer d b)
    (pass : Ground.audit d gs ss = true) {events : List Event}
    (yes : run a events [r] [] = true) : ¬ Holds b r := by
  rw [run_eq] at yes
  exact Compact.closed_job answer pass yes

end Gold.CornerChecked

/- On a consistent board a matching occupied literal is redundant, even
   when testing mutual compatibility among all the literals in a path.
   Keep every new literal, including repetitions, in its original order. -/
namespace Gold.CornerSparse
open Indexed Compact CornerGate CornerValid
open CornerReader (Callback Handler)

def extra (t : State) (s : Row) := s.filter fun v => (look t v.1).isNone

theorem fixed_member {r : Row} {v : Lit}
    (works : can (build r) v = true) (fixed : (look (build r) v.1).isNone ≠ true) :
    v ∈ r := by
  rcases v with ⟨x,u⟩
  simp only [can,look_build] at works fixed
  cases h : claimed r x with
  | none => simp [h] at fixed
  | some p =>
    simp only [h,Bool.and_eq_true,beq_iff_eq] at works
    obtain ⟨l,tail,e,_⟩ := List.lookup_eq_some_iff.mp h
    rw [e,works.1]; simp

theorem reduced {t : State} (ht : Valid t) (s : Row) (hs : s.all (can t) = true) :
    together (extra t s) = together s := by
  obtain ⟨r,rfl,_⟩ := ht
  simp only [List.all_eq_true] at hs
  have cross (v w : Lit) (hv : v ∈ s) (hw : w ∈ r) : compatible v w = true :=
    List.all_eq_true.mp ((can_build r v) ▸ hs v hv : r.all (compatible v) = true) w hw
  rw [together_eq,together_eq]
  apply Bool.eq_iff_iff.mpr
  simp only [Projection.joined,List.all_eq_true,extra,List.mem_filter]
  constructor
  · intro h v hv w hw
    by_cases bv : (look (build r) v.1).isNone = true
    · by_cases bw : (look (build r) w.1).isNone = true
      · exact h v ⟨hv,bv⟩ w ⟨hw,bw⟩
      · exact cross v w hv (fixed_member (hs w hw) bw)
    · rw [compat_symm]; exact cross w v hw (fixed_member (hs v hv) bv)
  · intro h v hv w hw
    exact h v hv.1 w hw.1

@[inline] def finish (a : Tables) (q : Query) (t : State) (s : Row) :=
  if together s && s.all (Compact.permits q) then
    let u := prepend s t
    if s.all (stars a u) then some u else none
  else none

theorem finish_eq (a : Tables) (q : Query) {t : State} (ht : Valid t)
    (s : Row) (hs : s.all (can t) = true) :
    finish a q t (extra t s) = tryFresh a q t s := by
  rw [finish,reduced ht s hs,tryFresh,afterJoin]
  unfold extra
  cases together s <;> rfl

/-- A vacant position consumes an unused tile. An occupied position
    prescribes one incoming edge, with no extra inventory requirement.
    A wrong-handed occupant cannot match any nonempty continuation
    through that position. Short paths retain the original zip semantics. -/
inductive Slot where
  | vacant (x : Seat) (i : Nat)
  | fixed (e : Nat)
  | impossible

@[inline] def prepareSlot (t : State) (w : Seat × Nat) : Slot :=
  match look t w.1 with
  | none => .vacant w.1 w.2
  | some p =>
    let e := edge w.1 p w.2
    if orient w.1 w.2 e == p then .fixed e else .impossible

@[inline] def free (t : State) (x : Seat) (i e : Nat) : Bool :=
  if h : e/3 < 160 then !(spent t (e/3) h)
  else t.row.all (compatible (x,orient x i e))

theorem free_eq (t : State) (x : Seat) (i e : Nat) (empty : look t x = none) :
    free t x i e = live t (x,orient x i e) := by
  simp only [free,live,empty,piece]

theorem exact_edge (x : Seat) (i p e : Nat)
    (ok : orient x i (edge x p i) = p) :
    (e == edge x p i) = (orient x i e == p) := by
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq]
  exact ⟨fun h => by rw [h,ok], fun h => by rw [←h,incoming]⟩

theorem wrong (x : Seat) (i p e : Nat)
    (bad : orient x i (edge x p i) ≠ p) : orient x i e ≠ p := by
  intro h
  apply bad; rw [←h,incoming]


-- Resolve the fixed placements once per menu. Check inventory before
-- materializing the row for a surviving alternative.
def extractNew (t : State) : List Slot → Path → Option Row
  | [],_ | _,[] => some []
  | .impossible::_,_::_ => none
  | .fixed b::g,e::p => if e == b then extractNew t g p else none
  | .vacant x i::g,e::p =>
    if free t x i e then
      match extractNew t g p with
      | none => none
      | some r => some ((x,orient x i e)::r)
    else none

theorem extract_eq {t : State} (ht : Valid t) (s : Shape) (p : Path) :
    extractNew t (s.map (prepareSlot t)) p = (decodeIf t s p).map (extra t) := by
  induction s generalizing p with
  | nil => rfl
  | cons w s ih =>
    rcases w with ⟨x,i⟩
    cases p with
    | nil => rfl
    | cons e p =>
      rw [List.map_cons,decodeIf,←live_eq ht]
      simp only [prepareSlot]
      cases h : look t x with
      | none =>
        simp only [extractNew,free_eq t x i e h,ih]
        cases live t (x,orient x i e) <;> cases decodeIf t s p <;>
          simp [extra,h]
      | some u =>
        by_cases ok : orient x i (edge x u i) = u
        · simp only [beq_iff_eq,ok,ite_true,extractNew,exact_edge x i u e ok,
            ih,live,h]
          cases orient x i e == u <;> cases decodeIf t s p <;>
            simp [extra,h]
        · simp [ok,extractNew,live,h,wrong x i u e ok]

@[inline] def attemptNew (a : Tables) (q : Query) (t : State) (g : List Slot) (p : Path) :=
  match extractNew t g p with
  | none => none
  | some r => finish a q t r

theorem attempt_eq (a : Tables) (q : Query) {t : State} (ht : Valid t) (s : Shape) (p : Path) :
    attemptNew a q t (s.map (prepareSlot t)) p = tryPath a q t s p := by
  rw [attemptNew,extract_eq ht,tryPath,decodeIf_eq]
  by_cases h : (Indexed.decode s p).all (can t) = true
  · simp only [h,ite_true,Option.map_some,finish_eq a q ht _ h]
  · simp [h]

end Gold.CornerSparse

/- A possible path must pass the original star lookup on every new
   placement and on all its occupied neighbours. The mixed-radix address
   is a linear form in the three ranks. Tabulate its coefficients in Lean. -/
namespace Gold.CornerStar
open Indexed Compact CornerGate CornerValid
open CornerReader (Callback Handler)

theorem pick_add (j a b c x y z i k l : Nat) :
    pick j a b c (x+i) (y+k) (z+l) =
    pick j a b c x y z + pick j a b c i k l := by
  unfold pick
  split <;> try rfl
  split <;> try rfl
  split <;> rfl

theorem pick_scale (j a b c x y z n : Nat) :
    pick j a b c (n*x) (n*y) (n*z) = n * pick j a b c x y z := by
  unfold pick
  split <;> try rfl
  split <;> try rfl
  split <;> simp

theorem key_add (d : Catalogue) (a b c x y z i j k : Nat) :
    slotKey d a b c (x+i) (y+j) (z+k) =
    slotKey d a b c x y z + slotKey d a b c i j k := by
  simp only [slotKey,pick_add,Nat.add_mul]
  omega

theorem key_scale (d : Catalogue) (a b c x y z n : Nat) :
    slotKey d a b c (n*x) (n*y) (n*z) = n * slotKey d a b c x y z := by
  simp only [slotKey,pick_scale,Nat.add_mul,Nat.mul_add,Nat.mul_assoc]

theorem linear (d : Catalogue) (a b c i j k : Nat) :
    slotKey d a b c i j k =
    i*slotKey d a b c 1 0 0 + j*slotKey d a b c 0 1 0 + k*slotKey d a b c 0 0 1 := by
  rw [← key_scale,← key_scale,← key_scale,← key_add,← key_add]
  simp

structure Column where
  side : Nat
  width : Nat
  stride : Nat

structure Plan where
  a : Column
  b : Column
  c : Column

-- Read widths with getD even when tabulating an undersized catalogue.
def weight (d : Catalogue) (a b c i j k : Nat) : Nat :=
  let x := a % 3
  let y := b % 3
  let z := c % 3
  let u := (d.mates.getD a default).size + 1
  let v := (d.mates.getD b default).size + 1
  let w := (d.mates.getD c default).size + 1
  (pick 0 x y z i j k * pick 1 x y z u v w + pick 1 x y z i j k) *
    pick 2 x y z u v w + pick 2 x y z i j k

theorem weight_eq (d : Catalogue) (a b c i j k : Nat) :
    weight d a b c i j k = slotKey d a b c i j k := by
  simp only [weight,slotKey,Array.getElem!_eq_getD]

def plan (d : Catalogue) (a b c : Nat) : Plan :=
  ⟨⟨a,(d.mates.getD a default).size,weight d a b c 1 0 0⟩,
   ⟨b,(d.mates.getD b default).size,weight d a b c 0 1 0⟩,
   ⟨c,(d.mates.getD c default).size,weight d a b c 0 0 1⟩⟩

def form (d : Catalogue) (h p : Nat) :=
  plan d (rawEdge h 0 p) (rawEdge h 1 p) (rawEdge h 2 p)

abbrev Cache := Vector (Vector Plan 960) 2
def cache (d : Catalogue) : Cache :=
  Vector.ofFn fun h => Vector.ofFn fun p => form d h.val p.val

@[inline] def readPlan (d : Catalogue) (db : Cache) (x : Seat) (p : Nat) : Plan :=
  let h := handBySeat x
  if i : h < 2 then
    if j : p < 960 then db[h][p] else form d h p
  else form d h p

theorem readPlan_eq (d : Catalogue) (x : Seat) (p : Nat) :
    readPlan d (cache d) x p = plan d (edge x p 0) (edge x p 1) (edge x p 2) := by
  have lt : handBySeat x < 2 := by rw [← handBySeat_eq]; exact Nat.mod_lt _ (by decide)
  by_cases b : p < 960 <;> simp [readPlan,b,lt,cache,form,edge,edgeTable,small_eq]

def frames : Vector (Vector Nat 6) 160 := Vector.ofFn fun x => Vector.ofFn fun p => frame x p.val
@[inline] def bit (x : Seat) (p : Pose) := frames[x][p%6]
theorem bit_eq (x : Seat) (p : Pose) : bit x p = frame x p := by simp [bit,frames,frame]

@[inline] def coordinate (a : Tables) (t : State) (x : Seat) (s : Nat) (v : Column) : Option Nat :=
  let y := neighbour x s
  match look t y with
  | none => some v.width
  | some q =>
    let i := rank a v.side (edge y q (toward y x).get!)
    if i == v.width then none else some i

theorem coord_eq (a : Tables) (t : State) (x : Seat) (s e n : Nat) :
    coordinate a t x s ⟨e,(a.d.mates.getD e default).size,n⟩ = axis a (look t) x s e := by
  simp only [coordinate,axis,Array.getElem!_eq_getD]
  rfl

def starAt (a : Tables) (db : Cache) (t : State) (x : Seat) (p : Pose) :=
  let u := readPlan a.d db x p
  match coordinate a t x 0 u.a with
  | none => false
  | some i =>
    match coordinate a t x 1 u.b with
    | none => false
    | some j =>
      match coordinate a t x 2 u.c with
      | none => false
      | some k =>
        (a.d.stars[p/6]![i*u.a.stride+j*u.b.stride+k*u.c.stride]!).testBit (bit x p)

theorem starAt_eq (a : Tables) (t : State) (x : Seat) (p : Pose) :
    starAt a (cache a.d) t x p = Indexed.star a (look t) x p := by
  simp only [starAt,Indexed.star,readPlan_eq,plan,weight_eq,coord_eq,bit_eq,←linear]
  rfl

@[inline] def around (a : Tables) (db : Cache) (t : State) (x : Seat) (j : Nat) :=
  let y := neighbour x j
  match look t y with
  | none => true
  | some p => starAt a db t y p

def testStars (a : Tables) (db : Cache) (t : State) (v : Lit) :=
  starAt a db t v.1 v.2 && (around a db t v.1 0 &&
    (around a db t v.1 1 && around a db t v.1 2))

theorem testStars_eq (a : Tables) (t : State) :
    testStars a (cache a.d) t = stars a t := by
  funext v
  simp only [testStars,stars,around,starAt_eq,List.all_cons,List.all_nil,Bool.and_true]
  rfl


@[inline] def finish (a : Tables) (db : Cache) (q : Query) (t : State) (s : Row) :=
  if together s && s.all (Compact.permits q) then
    let u := prepend s t
    if s.all (testStars a db u) then some u else none
  else none

@[inline] def attempt (a : Tables) (db : Cache) (q : Query) (t : State)
    (g : List CornerSparse.Slot) (p : Path) :=
  match CornerSparse.extractNew t g p with
  | none => none
  | some s => finish a db q t s

theorem attempt_eq (a : Tables) (q : Query) {t : State} (ht : Valid t) (s : Shape) (p : Path) :
    attempt a (cache a.d) q t (s.map (CornerSparse.prepareSlot t)) p = tryPath a q t s p := by
  rw [←CornerSparse.attempt_eq a q ht]
  simp only [attempt,CornerSparse.attemptNew,finish,CornerSparse.finish,testStars_eq]

def run (a : Tables) (db : Cache) (q : Query) (t : State) (g : List CornerSparse.Slot)
    (f : Callback) : Paths → Nat → Nat
  | [],k => k
  | p::ps,k =>
    match attempt a db q t g p with
    | none => run a db q t g f ps k
    | some u =>
      let j := f u k
      if j == 0 then 0 else run a db q t g f ps j

theorem run_eq (a : Tables) (q : Query) {t : State} (ht : Valid t)
    (s : Shape) (f : Callback) (ps : Paths) (k : Nat) :
    run a (cache a.d) q t (s.map (CornerSparse.prepareSlot t)) f ps k = pathsLoop a q t s f ps k := by
  induction ps generalizing k with
  | nil => rfl
  | cons p ps ih => simp only [run,pathsLoop,attempt_eq a q ht,ih]; rfl

def handle (a : Tables) (db : Cache) (q : Query) (t : State) (x : Seat) (j : Nat) (f : Callback) (k : Nat) :=
  match look t x,look t (leftSeat x j),look t (rightSeat x j) with
  | some p,some u,some v =>
    match menu a x p j u v with
    | none => 0
    | some ps => run a db q t ((gap x j).map (CornerSparse.prepareSlot t)) f ps k
  | _,_,_ => 0

def make (d : Catalogue) : CornerChecked.Reader d :=
  let a := Indexed.prepare d
  ⟨a,rfl,handle a (cache d),by
    intro q t ht
    funext x j f k
    change handle a (cache a.d) q t x j f k = _
    simp only [handle,cornerLoop,run_eq a q ht]
    cases look t x <;> cases look t (leftSeat x j) <;> cases look t (rightSeat x j) <;> rfl⟩

end Gold.CornerStar

/- Store all fixed geometry of each directed corner together. Reconstruct
   catalogue addresses with the original neighbour ranks. No fan lookup
   is interpreted as an empty fan unless it genuinely was one. -/
namespace Gold.CornerRoute
open Indexed Compact CornerGate CornerValid
open CornerReader (Callback Handler)

structure Route where
  center : Seat
  first : Nat
  second : Nat
  left : Seat
  right : Seat
  towardL : Nat
  towardR : Nat
  path : Shape
  offset : Nat

def route (x : Seat) (j : Nat) : Route :=
  let l := leftSeat x j
  let r := rightSeat x j
  let s := gap x j
  ⟨x,j,(j+direction x)%3,l,r,(toward l x).get!,(toward r x).get!,s,(s.length-1)*480⟩

def routes : Vector (Vector Route 3) 160 :=
  Vector.ofFn fun x => Vector.ofFn fun j => route x j.val

@[inline] def get (x : Seat) (j : Nat) :=
  if h : j < 3 then routes[x][j] else route x j

theorem get_eq (x : Seat) (j : Nat) : get x j = route x j := by
  by_cases h : j < 3 <;> simp [get,h,routes]

@[inline] def pull (a : Tables) (e b i h offset : Nat) : Option Paths :=
  if i ≥ a.d.mates[e]!.size || h ≥ a.d.mates[b]!.size then none
  else a.d.fans[offset+e]![i*a.d.mates[b]!.size+h]!

@[inline] def read (a : Tables) (r : Route) (p u v : Pose) : Option Paths :=
  let e := edge r.center p r.first
  let b := edge r.center p r.second
  let i := rank a e (edge r.left u r.towardL)
  let h := rank a b (edge r.right v r.towardR)
  pull a e b i h r.offset

theorem read_eq (a : Tables) (x : Seat) (j : Nat) (p u v : Pose) :
    read a (route x j) p u v = menu a x p j u v := by
  simp only [read,route]
  rfl

def handle (a : Tables) (db : CornerStar.Cache) (q : Query) (t : State)
    (x : Seat) (j : Nat) (f : Callback) (k : Nat) :=
  let r := get x j
  match look t x,look t r.left,look t r.right with
  | some p,some u,some v =>
    match read a r p u v with
    | none => 0
    | some ps => CornerStar.run a db q t (r.path.map (CornerSparse.prepareSlot t)) f ps k
  | _,_,_ => 0

theorem handle_eq (a : Tables) (db : CornerStar.Cache) : handle a db = CornerStar.handle a db := by
  funext q t x j f k
  simp only [handle,get_eq,CornerStar.handle,read_eq]
  rfl

def make (d : Catalogue) : CornerChecked.Reader d :=
  let a := Indexed.prepare d
  ⟨a,rfl,handle a (CornerStar.cache d),by
    rw [handle_eq]
    exact (CornerStar.make d).valid⟩

end Gold.CornerRoute

/- Test all short alternatives without building an intermediate list.
   The accepted row is exactly the sparse decoder's row. -/
namespace Gold.CornerFlat
open Indexed Compact CornerGate CornerValid
open CornerReader (Callback Handler)
open CornerSparse (Slot extractNew prepareSlot)
open CornerStar (Cache)

@[inline] def permitted (t : State) (slot : Slot) (e : Nat) : Bool :=
  match slot with
  | .impossible => false
  | .fixed b => e == b
  | .vacant x i => CornerSparse.free t x i e

@[inline] def place (s : Slot) (e : Nat) (r : Row) : Row :=
  match s with
  | .vacant x i => (x,orient x i e)::r
  | _ => r

theorem cons_eq (t : State) (s : Slot) (e : Nat) (g : List Slot) (p : Path) :
    extractNew t (s::g) (e::p) =
      if permitted t s e then (extractNew t g p).map (place s e) else none := by
  cases s with
  | impossible => rfl
  | fixed b =>
    rw [extractNew,permitted]
    cases e == b <;> cases extractNew t g p <;> rfl
  | vacant x i =>
    rw [extractNew,permitted]
    cases CornerSparse.free t x i e <;> cases extractNew t g p <;> rfl

@[inline] def three (t : State) (x y z : Slot) : Path → Option Row
  | [] => some []
  | [a] => if permitted t x a then some (place x a []) else none
  | [a,b] => if permitted t x a && permitted t y b then some (place x a (place y b [])) else none
  | a::b::c::_ =>
    if permitted t x a && (permitted t y b && permitted t z c) then some (place x a (place y b (place z c []))) else none

theorem three_eq (t : State) (x y z : Slot) (p : Path) :
    three t x y z p = extractNew t [x,y,z] p := by
  match p with
  | [] => rfl
  | [a] => rw [three,cons_eq]; cases permitted t x a <;> rfl
  | [a,b] =>
    rw [three,cons_eq,cons_eq]
    cases permitted t x a <;> cases permitted t y b <;> rfl
  | a::b::c::_ =>
    rw [three,cons_eq,cons_eq,cons_eq]
    cases permitted t x a <;> cases permitted t y b <;> cases permitted t z c <;> rfl

end Gold.CornerFlat

/- Each new placement checks its own star on the extended board. A star
   of another new placement therefore need not be checked as a neighbour.
   Every old occupied neighbour is still tested with the new board. -/
namespace Gold.CornerOnce
open Indexed Compact CornerGate CornerValid
open CornerReader (Callback Handler)
open CornerStar (Cache testStars)
open CornerSparse (Slot prepareSlot extractNew)

@[inline] def outer (a : Tables) (db : Cache) (before after : State) (x : Seat) (j : Nat) :=
  let y := neighbour x j
  match look before y with
  | none => true
  | some p => CornerStar.starAt a db after y p

def once (a : Tables) (db : Cache) (before after : State) (v : Lit) :=
  CornerStar.starAt a db after v.1 v.2 && (outer a db before after v.1 0 &&
    (outer a db before after v.1 1 && outer a db before after v.1 2))

def Fresh (t : State) (s : Row) := ∀ v ∈ s, look t v.1 = none

theorem after_look {t : State} (ht : Valid t) (s : Row) (y : Seat) :
    look (prepend s t) y = (s.lookup y).or (look t y) := by
  obtain ⟨r,rfl,_⟩ := ht
  simp only [prepend_build,look_build,claimed,List.lookup_append]

theorem outer_eq (a : Tables) (db : Cache) {t : State} (ht : Valid t)
    {s : Row} (fresh : Fresh t s)
    (self : ∀ v ∈ s, CornerStar.starAt a db (prepend s t) v.1 v.2 = true)
    (x : Seat) (j : Nat) :
    outer a db t (prepend s t) x j = CornerStar.around a db (prepend s t) x j := by
  simp only [outer,CornerStar.around,after_look ht]
  cases h : s.lookup (neighbour x j) with
  | none => rfl
  | some p =>
    obtain ⟨l,tail,e,_⟩ := List.lookup_eq_some_iff.mp h
    have mem : (neighbour x j,p) ∈ s := by rw [e]; simp
    have found := self _ mem
    have clear := fresh _ mem
    simp only at found clear
    rw [clear]
    exact found.symm

theorem all_eq (a : Tables) (db : Cache) {t : State} (ht : Valid t)
    {s : Row} (fresh : Fresh t s) :
    s.all (once a db t (prepend s t)) = s.all (testStars a db (prepend s t)) := by
  apply Bool.eq_iff_iff.mpr
  simp only [List.all_eq_true,once,testStars,Bool.and_eq_true]
  constructor
  · intro h v hv
    simp only [← outer_eq a db ht fresh (fun w hw => (h w hw).1)]
    exact h v hv
  · intro h v hv
    simp only [outer_eq a db ht fresh (fun w hw => (h w hw).1)]
    exact h v hv

@[inline] def finish (a : Tables) (db : Cache) (q : Query) (t : State) (s : Row) :=
  if together s && s.all (Compact.permits q) then
    let u := prepend s t
    if s.all (once a db t u) then some u else none
  else none

theorem finish_eq (a : Tables) (db : Cache) (q : Query) {t : State} (ht : Valid t)
    {s : Row} (fresh : Fresh t s) :
    finish a db q t s = CornerStar.finish a db q t s := by
  simp only [finish,CornerStar.finish,all_eq a db ht fresh]

theorem freshRow {t : State} (ht : Valid t) (s : Shape) (p : Path)
    {r : Row} (good : extractNew t (s.map (prepareSlot t)) p = some r) : Fresh t r := by
  rw [CornerSparse.extract_eq ht] at good
  obtain ⟨z,_,rfl⟩ := Option.map_eq_some_iff.mp good
  intro v hv
  exact Option.isNone_iff_eq_none.mp (List.mem_filter.mp hv).2


def run (a : Tables) (db : Cache) (q : Query) (t : State)
    (x y z : Slot) (f : Callback) : Paths → Nat → Nat
  | [],k => k
  | p::ps,k =>
    let u := match CornerFlat.three t x y z p with
      | none => none
      | some r => finish a db q t r
    match u with
    | none => run a db q t x y z f ps k
    | some next =>
      let j := f next k
      if j == 0 then 0 else run a db q t x y z f ps j

theorem run_eq (a : Tables) (db : Cache) (q : Query) {t : State} (ht : Valid t)
    (s : Shape) (x y z : Slot) (hs : s.map (prepareSlot t) = [x,y,z])
    (f : Callback) (ps : Paths) (k : Nat) :
    run a db q t x y z f ps k = CornerStar.run a db q t [x,y,z] f ps k := by
  induction ps generalizing k with
  | nil => rfl
  | cons p ps ih =>
    simp only [run,CornerStar.run,CornerStar.attempt,CornerFlat.three_eq,ih]
    cases h : extractNew t [x,y,z] p with
    | none => rfl
    | some r =>
      have e : Fresh t r := freshRow ht s p (by rwa [hs])
      simp only [finish_eq a db q ht e]

@[inline] def batch (a : Tables) (db : Cache) (q : Query) (t : State)
    (s : Shape) (f : Callback) (ps : Paths) (k : Nat) :=
  match s with
  | [x,y,z] => run a db q t (prepareSlot t x) (prepareSlot t y) (prepareSlot t z) f ps k
  | _ => CornerStar.run a db q t (s.map (prepareSlot t)) f ps k

theorem batch_eq (a : Tables) (db : Cache) (q : Query) {t : State} (ht : Valid t)
    (s : Shape) (f : Callback) (ps : Paths) (k : Nat) :
    batch a db q t s f ps k = CornerStar.run a db q t (s.map (prepareSlot t)) f ps k := by
  unfold batch
  split
  · rename_i x y z
    exact run_eq _ _ _ ht [x,y,z] _ _ _ rfl _ _ _
  · rfl

def handle (a : Tables) (db : Cache) (q : Query) (t : State)
    (x : Seat) (j : Nat) (f : Callback) (k : Nat) :=
  let r := CornerRoute.get x j
  match look t x,look t r.left,look t r.right with
  | some p,some u,some v =>
    match CornerRoute.read a r p u v with
    | none => 0
    | some ps => batch a db q t r.path f ps k
  | _,_,_ => 0

def make (d : Catalogue) : CornerChecked.Reader d :=
  let a := Indexed.prepare d
  ⟨a,rfl,handle a (CornerStar.cache d),by
    intro q t ht
    refine Eq.trans ?_ ((CornerRoute.make d).valid q t ht)
    change _ = CornerRoute.handle a (CornerStar.cache d) q t
    funext x j f k
    simp only [handle,CornerRoute.handle,batch_eq a _ q ht]⟩

end Gold.CornerOnce


namespace Gold.CornerProof
open Compact
def prepare := CornerOnce.make

theorem accept_eq (d : Catalogue) :
    CornerChecked.accept (prepare d) = Indexed.accept (Indexed.prepare d) :=
  CornerChecked.accept_indexed _

theorem run_eq (d : Catalogue) :
    CornerChecked.run (prepare d) = Indexed.run (Indexed.prepare d) :=
  CornerChecked.run_indexed _

variable {d : Catalogue} {b : Board} {r : Row} {q : Query}
  {gs : List Transport.Map} {ss : List Recovery.Layer} {data : ByteArray}

theorem checked_coverage (answer : Line.Answer d b)
    (pass : Ground.audit d gs ss = true) (hr : Holds b r)
    (accepted : CornerChecked.accept (prepare d) r q data = true) : b q.seat ∈ q.kept :=
  CornerChecked.checked_coverage _ answer pass hr accepted

theorem checked_job (answer : Line.Answer d b)
    (pass : Ground.audit d gs ss = true) (hr : Holds b r)
    {events : List Event} {exits : Group}
    (yes : CornerChecked.run (prepare d) events [r] exits = true) : Covers b exits :=
  CornerChecked.checked_job _ answer pass hr yes

theorem checked_closed (answer : Line.Answer d b)
    (pass : Ground.audit d gs ss = true) {events : List Event}
    (yes : CornerChecked.run (prepare d) events [r] [] = true) : ¬ Holds b r :=
  CornerChecked.checked_closed _ answer pass yes

#print axioms accept_eq
#print axioms run_eq
#print axioms checked_coverage
#print axioms checked_job
#print axioms checked_closed
end Gold.CornerProof
