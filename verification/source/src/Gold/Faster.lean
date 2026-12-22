import Gold.Compact

/- Finite tables are constructed solely from the catalogue that the
   original reader receives. Off the fast path use the same functions.
   No theorem assumes a hand convention or trusted external index. -/
namespace Gold.Indexed

abbrev Matrix (α : Type) := Vector (Vector α 480) 480

def matrix (f : Nat → Nat → α) : Matrix α :=
  Vector.ofFn fun i => Vector.ofFn fun j => f i.val j.val

@[inline] def fetch (v : Matrix α) (f : Nat → Nat → α) (i j : Nat) : α :=
  if h : i < 480 then
    if k : j < 480 then v[i][j] else f i j
  else f i j

theorem fetch_matrix (f : Nat → Nat → α) (i j : Nat) :
    fetch (matrix f) f i j = f i j := by
  by_cases h : i < 480 <;> by_cases k : j < 480 <;> simp [fetch,h,k,matrix]

def getRank (d : Catalogue) (i j : Nat) := (d.mates.getD i default).idxOf j
def allowed (d : Catalogue) (i j : Nat) := (d.screened.getD i default).contains j

-- The translated pose of a screened mate depends only on the hand,
-- incoming side and mate number. Materialise each of the six lists once.
def orientWith (h s e : Nat) :=
  let dir := if h = 0 then 1 else 2
  6*(e/3) + 2*((e%3 + h + (3-dir)*s)%3) + h

def translated (d : Catalogue) (h s e : Nat) :=
  (d.screened.getD e default).toList.map (orientWith h s)

abbrev ContactsTable := Vector (Vector (Vector (List Pose) 480) 3) 2

def contacts (d : Catalogue) : ContactsTable :=
  Vector.ofFn fun h => Vector.ofFn fun s => Vector.ofFn fun e =>
    translated d h.val s.val e.val

structure Tables where
  d : Catalogue
  ranks : Matrix Nat
  pairs : Matrix Bool
  poses : ContactsTable

def prepare (d : Catalogue) : Tables :=
  ⟨d,matrix (getRank d), matrix (allowed d), contacts d⟩

@[inline] def rank (a : Tables) := fetch a.ranks (getRank a.d)
@[inline] def pair (a : Tables) := fetch a.pairs (allowed a.d)

theorem rank_eq (d : Catalogue) (i j : Nat) :
    rank (prepare d) i j = d.mates[i]!.idxOf j := by
  rw [Array.getElem!_eq_getD]; exact fetch_matrix (getRank d) i j

theorem pair_eq (d : Catalogue) (i j : Nat) :
    pair (prepare d) i j = d.screened[i]!.contains j := by
  rw [Array.getElem!_eq_getD]; exact fetch_matrix (allowed d) i j

def rawEdge (h s p : Nat) :=
  let dir := if h = 0 then 1 else 2
  3*(p/6) + (p%6/2 + 3 - h + dir*s)%3

abbrev Small (n : Nat) := Vector (Vector (Vector Nat n) 3) 2

def makeSmall (n : Nat) (f : Nat → Nat → Nat → Nat) : Small n :=
  Vector.ofFn fun i => Vector.ofFn fun j => Vector.ofFn fun k => f i.val j.val k.val

@[inline] def small {n : Nat} (v : Small n) (f : Nat → Nat → Nat → Nat)
    (x : Seat) (s e : Nat) : Nat :=
  let h := handBySeat x
  if ih : h < 2 then
    if is : s < 3 then
      if ie : e < n then v[h][s][e] else f h s e
    else f h s e
  else f h s e

theorem small_eq (n : Nat) (f : Nat → Nat → Nat → Nat) (x : Seat) (s e : Nat) :
    small (makeSmall n f) f x s e = f (handBySeat x) s e := by
  by_cases h : handBySeat x < 2 <;> by_cases i : s < 3 <;> by_cases j : e < n <;>
    simp [small,h,i,j,makeSmall]

def edgeTable := makeSmall 960 rawEdge
def orientTable := makeSmall 480 orientWith

@[inline] def edge (x : Seat) (p s : Nat) := small edgeTable rawEdge x s p
@[inline] def orient (x : Seat) (s e : Nat) := small orientTable orientWith x s e

theorem edge_eq : edge = side := by
  funext x p i; rw [edge,edgeTable,small_eq,←handBySeat_eq]; rfl
theorem orient_eq : orient = facePose := by
  funext x i e; rw [orient,orientTable,small_eq,←handBySeat_eq]; rfl

@[inline] def choices (a : Tables) (x : Seat) (s e : Nat) : List Pose :=
  let h := handBySeat x
  if ih : h < 2 then
    if is : s < 3 then
      if ie : e < 480 then a.poses[h][s][e] else translated a.d h s e
    else translated a.d h s e
  else translated a.d h s e

theorem choices_eq (d : Catalogue) (x : Seat) (s e : Nat) :
    choices (prepare d) x s e = d.screened[e]!.toList.map (facePose x s) := by
  unfold choices
  have z : facePose x s = orientWith (handBySeat x) s := by
    rw [←handBySeat_eq]; rfl
  rw [Array.getElem!_eq_getD, z]
  by_cases h : handBySeat x < 2 <;> by_cases i : s < 3 <;> by_cases j : e < 480 <;>
    simp [h,i,j,prepare,contacts,translated]

@[inline] def fastFit (a : Tables) (x : Seat) (p : Pose) (y : Seat) (q : Pose) :=
  match toward x y, toward y x with
  | some i,some j => pair a (edge x p i) (edge y q j)
  | _,_ => false

theorem fit_eq (d : Catalogue) : fastFit (prepare d) = fit d := by
  funext x p y q
  simp only [fastFit,fit,pair_eq,edge_eq]
  rfl

def menu (a : Tables) (y : Seat) (p : Pose) (j : Nat) (u v : Pose) : Option (List (List Nat)) := do
  let left := leftSeat y j
  let right := rightSeat y j
  let e := edge y p j
  let b := edge y p ((j+direction y)%3)
  let i := rank a e (edge left u (toward left y).get!)
  let h := rank a b (edge right v (toward right y).get!)
  if i ≥ a.d.mates[e]!.size || h ≥ a.d.mates[b]!.size then return ← none
  let shape := gap y j
  let key := i*a.d.mates[b]!.size+h
  a.d.fans[(shape.length-1)*480+e]![key]!

abbrev Shape := List (Seat × Nat)

def decode (shape : Shape) (path : List Nat) :=
  shape.zipWith (fun (x,entry) e => (x,orient x entry e)) path

def fastFan (a : Tables) (y : Seat) (p : Pose) (j : Nat) (u v : Pose) : Option Group :=
  (menu a y p j u v).map (List.map (decode (gap y j)))

theorem fan_eq (d : Catalogue) : fastFan (prepare d) = fan d := by
  funext y p j u v
  have z (s : Shape) : decode s =
      fun path => s.zipWith (fun (x,i) e => (x,facePose x i e)) path := by
    funext path; simp only [decode,orient_eq]
  have push (c : Bool) (o : Option (List (List Nat))) (f : List (List Nat) → Group) :
      (if c then none else o).map f = if c then none else o.bind (fun ps => some (f ps)) := by
    cases c <;> cases o <;> rfl
  simp only [fastFan,menu,fan,rank_eq,edge_eq,z,push]
  rfl

/-- A missing neighbour uses the wildcard index, while a present but
    incompatible neighbour stops the check. Those are different cases. -/
@[inline] def axis (a : Tables) (l : PartialBoard) (x : Seat) (s e : Nat) : Option Nat :=
  let y := neighbour x s
  let n := a.d.mates[e]!.size
  match l y with
  | none => some n
  | some q =>
    let i := rank a e (edge y q (toward y x).get!)
    if i == n then none else some i

open Stars in
theorem axis_step (d : Catalogue) (l : PartialBoard) (x : Seat) (p : Pose)
    (r w : Axis) (i : Nat) (is : List Nat) :
    readStar d x p l r w (i::is) =
    let e := edge x p i
    match axis (prepare d) l x i e with
    | none => false
    | some u => readStar d x p l (r.set! (e%3) u)
        (w.set! (e%3) (d.mates[e]!.size + 1)) is := by
  rw [Stars.move]
  simp only [axis,rank_eq,edge_eq,fill,grow]
  cases h : l (neighbour x i) with
  | none => rfl
  | some q =>
    simp only [prepare]
    by_cases bad : (d.mates[side x p i]!.idxOf (side (neighbour x i) q
        (toward (neighbour x i) x).get!) == d.mates[side x p i]!.size) = true
    · simp only [bad]; rfl
    · simp only [bad]; rfl

-- Read one slot after three functional array updates. Later writes
-- take precedence, even if the three indices are not a permutation.
@[inline] def pick (j a b c u v w : Nat) :=
  if c = j then w else if b = j then v else if a = j then u else 0

theorem pick_eq (j : Nat) (h : j < 3) (a b c u v w : Nat) :
    (((#[0,0,0].set! a u).set! b v).set! c w)[j]! = pick j a b c u v w := by
  rw [Stars.cell _ (by simp) _ _ _ h, Stars.cell _ (by simp) _ _ _ h,
      Stars.cell _ (by simp) _ _ _ h]
  have hj : j = 0 ∨ j = 1 ∨ j = 2 := by omega
  rcases hj with rfl | rfl | rfl <;> rfl

@[inline] def slotKey (d : Catalogue) (e f g i j k : Nat) : Nat :=
  let a := e%3
  let b := f%3
  let c := g%3
  let x := d.mates[e]!.size+1
  let y := d.mates[f]!.size+1
  let z := d.mates[g]!.size+1
  (pick 0 a b c i j k * pick 1 a b c x y z + pick 1 a b c i j k) *
    pick 2 a b c x y z + pick 2 a b c i j k

@[inline] def star (a : Tables) (l : PartialBoard) (x : Seat) (p : Pose) : Bool :=
  let e := edge x p 0
  match axis a l x 0 e with
  | none => false
  | some u =>
    let f := edge x p 1
    match axis a l x 1 f with
    | none => false
    | some v =>
      let g := edge x p 2
      match axis a l x 2 g with
      | none => false
      | some w => (a.d.stars[p/6]![slotKey a.d e f g u v w]!).testBit (frame x p)

theorem star_eq (d : Catalogue) : star (prepare d) = starAt d := by
  funext l x p
  rw [Stars.original]
  simp only [star, axis_step]
  cases axis (prepare d) l x 0 (edge x p 0) with
  | none => rfl
  | some u =>
    cases axis (prepare d) l x 1 (edge x p 1) with
    | none => rfl
    | some v =>
      cases axis (prepare d) l x 2 (edge x p 2) with
      | none => rfl
      | some w =>
        simp only [Stars.readStar,List.forIn_nil,pure,Stars.finish,
          pick_eq 0 (by decide),pick_eq 1 (by decide),pick_eq 2 (by decide)]
        rfl

#print axioms star_eq

end Gold.Indexed
