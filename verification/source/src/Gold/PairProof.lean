import Gold.CornerProof

/- A seat with two occupied neighbours. Each bit states a necessary contact
   condition, independent of the rest of the board and the available pieces.
   Construct all masks inside Lean, using only the same screened edge lists. -/
namespace Gold.PairCheck
open Indexed Compact

def turn (x : Seat) (s k : Nat) :=
  ((3-direction x)*s + direction x*k)%3

@[inline] def step (e u : Nat) := 3*(e/3) + (e%3+u)%3

theorem step_eq (x : Seat) (s k e : Nat) :
    edge x (orient x s e) k = step e (turn x s k) := by
  rw [edge_eq, orient_eq]
  have h : hand x < 2 := Nat.mod_lt _ (by decide)
  have h' : hand x = 0 ∨ hand x = 1 := by omega
  unfold side facePose step turn direction
  rcases h' with hx|hx <;> simp [hx] <;> omega

def bits : List Nat → Nat
  | [] => 0
  | x::xs => (if x < 480 then 2^x else 0) ||| bits xs

theorem bits_read (l : List Nat) {j : Nat} (hj : j < 480) :
    (bits l).testBit j = true ↔ j ∈ l := by
  induction l with
  | nil => simp [bits]
  | cons x xs ih =>
    rw [bits,Nat.testBit_or,Bool.or_eq_true,ih,List.mem_cons]
    by_cases h : x < 480
    · simp [h,Nat.testBit_two_pow,eq_comm]
    · have ne : j ≠ x := by omega
      simp [h,ne]

def mask (d : Catalogue) (i : Nat) := bits (d.screened.getD i default).toList
abbrev Masks := Vector Nat 480
def tab (f : Nat → Nat) : Masks := Vector.ofFn (fun i => f i.val)
@[inline] def fetchMask (v : Masks) (f : Nat → Nat) (i : Nat) :=
  if h : i < 480 then v[i] else f i

theorem tab_read (f : Nat → Nat) (i : Nat) : fetchMask (tab f) f i = f i := by
  by_cases h : i < 480 <;> simp [tab,fetchMask,h]

def unionOf (f : Nat → Nat) : List Nat → Nat
  | [] => 0
  | x::xs => f x ||| unionOf f xs

theorem union_read (f : Nat → Nat) (l : List Nat) (j : Nat) :
    (unionOf f l).testBit j = true ↔ ∃ x ∈ l, (f x).testBit j = true := by
  induction l with
  | nil => simp [unionOf]
  | cons x xs ih => simp [unionOf,Nat.testBit_or,ih]

def row (d : Catalogue) (v : Masks) (u i : Nat) :=
  unionOf (fun e => fetchMask v (mask d) (step e u)) (d.screened.getD i default).toList

abbrev PairTable := Vector Masks 3
def table (d : Catalogue) : PairTable :=
  let v := tab (mask d)
  Vector.ofFn fun u => tab (row d v u.val)

@[inline] def possible (db : PairTable) (u i j : Nat) :=
  if hu : u < 3 then
    if hi : i < 480 then
      if j < 480 then db[u][i].testBit j else true
    else true
  else true

theorem support (d : Catalogue) (u i e j : Nat)
    (he : e ∈ (d.screened.getD i default).toList)
    (hj : pair (prepare d) (step e u) j = true) :
    possible (table d) u i j = true := by
  simp only [possible]
  split
  case isFalse => rfl
  split
  case isFalse => rfl
  split
  case isFalse => rfl
  rename_i lt
  simp only [table,tab,Vector.getElem_ofFn,row,union_read]
  refine ⟨e,he,?_⟩
  change (fetchMask (tab (mask d)) (mask d) (step e u)).testBit j = true
  rw [tab_read,mask,bits_read _ lt,←List.contains_iff_mem,Array.contains_toList]
  rwa [pair_eq, Array.getElem!_eq_getD] at hj


-- Return both side at the vacancy and the printed edge of its neighbour.
abbrev Request := Nat × Nat
@[inline] def demand (t : State) (x : Seat) (j : Nat) : Option Request := do
  let y := neighbour x j
  let q ← look t y
  let i ← toward y x
  let s ← toward x y
  return (s,edge y q i)

theorem need (a : Tables) (t : State) (x : Seat) (p : Pose)
    (ok : clean a t x p = true) (k : Nat) (hk : k ∈ [0,1,2]) (r : Request)
    (hr : demand t x k = some r) : pair a (edge x p r.1) r.2 = true := by
  simp only [clean,Bool.and_eq_true] at ok
  have good := List.all_eq_true.mp ok.2 k hk
  simp only [demand] at hr
  simp only [fastFit] at good
  cases q : look t (neighbour x k) <;>
    cases i : toward (neighbour x k) x <;> cases s : toward x (neighbour x k) <;>
    simp [q,i,s] at hr good
  subst r
  simp only
  exact good

@[inline] def passes (db : PairTable) (x : Seat) (r b : Request) :=
  possible db (turn x r.1 b.1) r.2 b.2

theorem necessary (d : Catalogue) (t : State) (x : Seat) (r b : Request)
    (p : Pose) (hp : p ∈ choices (prepare d) x r.1 r.2)
    (ok : clean (prepare d) t x p = true) (k : Nat) (hk : k ∈ [0,1,2])
    (hd : demand t x k = some b) : passes (table d) x r b = true := by
  rw [choices_eq,Array.getElem!_eq_getD,←orient_eq] at hp
  obtain ⟨e,he,rfl⟩ := List.mem_map.mp hp
  have h := need (prepare d) t x _ ok k hk b hd
  rw [step_eq] at h
  exact support d _ _ e _ he h

@[inline] def survivors (a : Tables) (t : State) (x : Seat) (r : Request) :=
  (choices a x r.1 r.2).filter (clean a t x)

-- For a positive bit, retain the actual ordered candidates as well.
-- A list entry is a physical edge, so no seat or pose index is needed.
abbrev Orders := Matrix (List Nat) × Matrix (List Nat)

def select (a : Tables) (db : PairTable) (u i j : Nat) :=
  if possible db u i j then
    (a.d.screened.getD i default).toList.filter fun e => pair a (step e u) j
  else []

def orders (a : Tables) :=
  let db := table a.d
  (matrix (select a db 1),matrix (select a db 2))

@[inline] def query (a : Tables) (db : Orders) (u i j : Nat) :=
  if hi : i < 480 then
    if hj : j < 480 then
      if u == 1 then db.1[i][j]
      else if u == 2 then db.2[i][j]
      else select a (table a.d) u i j
    else select a (table a.d) u i j
  else select a (table a.d) u i j

theorem query_eq (a : Tables) (u i j : Nat) :
    query a (orders a) u i j = select a (table a.d) u i j := by
  by_cases hi : i < 480 <;> by_cases hj : j < 480 <;>
    by_cases h : u = 1 <;> by_cases g : u = 2 <;>
    simp [query,hi,hj,h,g,orders,matrix]

-- Filtering first cannot change the relative order or multiplicity.
theorem extra_test (l : List Nat) (f g : Nat → Bool) (h : ∀ e, g e = true → f e = true) :
    (l.filter f).filter g = l.filter g := by
  rw [List.filter_filter]
  have eq : (fun e => g e && f e) = g := by
    funext e
    cases hg : g e with
    | false => simp
    | true => simp [h e hg]
  rw [eq]

@[inline] def narrowed (a : Tables) (db : Orders) (t : State) (x : Seat) (r b : Request) :=
  let xs := query a db (turn x r.1 b.1) r.2 b.2
  (xs.map (orient x r.1)).filter (clean a t x)

theorem narrowed_eq (d : Catalogue) (t : State) (x : Seat) (r b : Request)
    (k : Nat) (hk : k ∈ [0,1,2]) (hd : demand t x k = some b) :
    narrowed (prepare d) (orders (prepare d)) t x r b = survivors (prepare d) t x r := by
  unfold narrowed
  rw [query_eq]
  simp only [select,show (prepare d).d = d from rfl]
  split
  · simp only [survivors,choices_eq,Array.getElem!_eq_getD,←orient_eq,List.filter_map]
    refine congrArg _ (extra_test _ _ _ ?_)
    intro e he
    have h := need (prepare d) t x (orient x r.1 e) he k hk b hd
    rw [step_eq] at h
    exact h
  · rename_i h
    simp only [List.map_nil,List.filter_nil]
    exact (List.filter_eq_nil_iff.mpr fun p hp ok => h (necessary d t x r b p hp ok k hk hd)).symm

@[inline] def screen (a : Tables) (db : Orders) (t : State) (x : Seat) (j : Nat) (r : Request) :=
  match demand t x ((j+1)%3) with
  | some b => narrowed a db t x r b
  | none =>
    match demand t x ((j+2)%3) with
    | some b => narrowed a db t x r b
    | none => survivors a t x r

theorem screen_eq (d : Catalogue) (t : State) (x : Seat) (j : Nat) (r : Request) :
    screen (prepare d) (orders (prepare d)) t x j r = survivors (prepare d) t x r := by
  have h (n : Nat) : n%3 ∈ [0,1,2] := by simp; omega
  unfold screen
  split
  · rename_i b hb; exact narrowed_eq d t x r b _ (h _) hb
  · split
    · rename_i b hb; exact narrowed_eq d t x r b _ (h _) hb
    · rfl

def readAt (a : Tables) (db : Orders) (t : State) (x : Seat) (j : Nat) :=
  (demand t x j).map (screen a db t x j)

theorem readAt_eq (d : Catalogue) (t : State) (x : Seat) (j : Nat) :
    readAt (prepare d) (orders (prepare d)) t x j = Indexed.contact (prepare d) t x j := by
  simp only [readAt,funext (screen_eq d t x j),demand,Indexed.contact]
  cases look t (neighbour x j) <;> cases toward (neighbour x j) x <;>
    cases toward x (neighbour x j) <;> simp only [Option.bind_eq_bind,Option.bind_some,Option.bind_none,Option.pure_def, Option.map_some,Option.map_none, survivors]




def fastSplit (a : Tables) (db : Orders) (t : State) (x : Seat) : Option Group := do
  if !(look t x).isNone then return ← none
  let ps ← match readAt a db t x 0 with
    | some ps => some ps
    | none => match readAt a db t x 1 with
      | some ps => some ps
      | none => readAt a db t x 2
  return (ps.mergeSort (fun p q => edge x p 0 ≤ edge x q 0)).map fun p => [(x,p)]

theorem fastSplit_eq (d : Catalogue) :
    fastSplit (prepare d) (orders (prepare d)) = Indexed.split (prepare d) := by
  funext t x
  simp only [fastSplit,readAt_eq,Indexed.split]
  cases Indexed.contact (prepare d) t x 0 <;>
    cases Indexed.contact (prepare d) t x 1 <;> rfl

/-- Carry an equality witness for the entire ordered list. An empty list
    succeeds, whereas the absence of a contact remains a failure. -/
structure Reader (d : Catalogue) where
  old : CornerChecked.Reader d
  divide : State → Seat → Option Group
  correct : divide = Indexed.split old.base

def make (d : Catalogue) : Reader d :=
  let a := CornerProof.prepare d
  ⟨a,fastSplit a.base (orders (prepare d)),by rw [a.correct]; exact fastSplit_eq d⟩

variable {d : Catalogue}

def visit (a : Reader d) (q : Query) (data : ByteArray) : Nat → State → Nat → Nat
  | 0,_,_ => 0
  | n+1,t,k =>
    let op := LocalTree.read data k
    if h : op < 160 then
      branch a.old.base q t (a.divide t ⟨op,h⟩) (visit a q data n) (k+1)
    else
      let id := LocalTree.read data (k+1)
      if hy : id < 160 then
        let y : Seat := ⟨id,hy⟩
        if op < 193 then
          if closedAt a.old.base.d (look t) 5280 y (op-160) && allSeats.any (fun x => (look t x).isNone)
          then k+2 else 0
        else if op < 196 then
          a.old.handle q t y (op-193) (visit a q data n) (k+2)
        else 0
      else 0

theorem visit_eq (a : Reader d) (q : Query) (data : ByteArray) (fuel : Nat) :
    visit a q data fuel = CornerChecked.visit a.old q data fuel := by
  induction fuel with
  | zero => funext t k; rfl
  | succ n ih =>
    funext t k
    simp only [visit,CornerChecked.visit,ih,a.correct]

def accept (a : Reader d) (r : Row) (q : Query) (data : ByteArray) : Bool :=
  if together r then data.size != 0 && visit a q data 161 (build r) 0 == data.size
  else Indexed.accept a.old.base r q data

theorem accept_old (a : Reader d) : accept a = CornerChecked.accept a.old := by
  funext r q data
  simp only [accept,CornerChecked.accept,visit_eq]

def run (a : Reader d) : List Event → Group → Group → Bool
  | [],todo,exits => todo.isEmpty && exits.isEmpty
  | _::_,[],_ => false
  | .emit::_,_::_,[] => false
  | .emit::es,r::rs,out::outs => decide (r = out) && run a es rs outs
  | .split q data::es,r::rs,exits =>
    LocalTree.vacant r q.seat && decide q.kept.Nodup && accept a r q data &&
      run a es (children r q ++ rs) exits

theorem run_old (a : Reader d) : run a = CornerChecked.run a.old := by
  funext events todo exits
  induction events generalizing todo exits with
  | nil => rfl
  | cons e es ih =>
    cases todo <;> cases exits <;> cases e <;>
      simp only [run,CornerChecked.run,accept_old,ih]

theorem accept_eq (a : Reader d) : accept a = Indexed.accept (prepare d) :=
  (accept_old a).trans (CornerChecked.accept_indexed a.old)
theorem run_eq (a : Reader d) : run a = Indexed.run (prepare d) :=
  (run_old a).trans (CornerChecked.run_indexed a.old)

variable {b : Board} {r : Row} {q : Query}
  {gs : List Transport.Map} {ss : List Recovery.Layer} {data : ByteArray}

theorem checked_coverage (a : Reader d) (answer : Line.Answer d b)
    (pass : Ground.audit d gs ss = true) (hr : Holds b r)
    (accepted : accept a r q data = true) : b q.seat ∈ q.kept := by
  rw [accept_old] at accepted
  exact CornerChecked.checked_coverage a.old answer pass hr accepted

theorem checked_job (a : Reader d) (answer : Line.Answer d b)
    (pass : Ground.audit d gs ss = true) (hr : Holds b r)
    {events : List Event} {exits : Group}
    (yes : run a events [r] exits = true) : Covers b exits := by
  rw [run_old] at yes
  exact CornerChecked.checked_job a.old answer pass hr yes

theorem checked_closed (a : Reader d) (answer : Line.Answer d b)
    (pass : Ground.audit d gs ss = true) {events : List Event}
    (yes : run a events [r] [] = true) : ¬ Holds b r := by
  rw [run_old] at yes
  exact CornerChecked.checked_closed a.old answer pass yes

#print axioms fastSplit_eq
#print axioms accept_eq
#print axioms run_eq
#print axioms checked_coverage
#print axioms checked_job
#print axioms checked_closed
end Gold.PairCheck
