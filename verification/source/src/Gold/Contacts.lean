import Gold.OneLoop

/- A physical side occurs once. Its neighbour has a unique side there,
   and a given pair of triangular pieces cannot meet again along a
   different edge. Derive these facts from the board and mesh, without
   assuming any of the precomputed mate restrictions. -/
namespace Gold.Contacts
open Chain Tour

def directions := [0,1,2]

def mesh : Bool :=
  allSeats.all fun x => directions.all fun i =>
    let y := neighbour x i
    x != y && toward x y == some i && (toward y x).isSome

structure Complete (d : Catalogue) (b : Board) : Prop where
  unique : ∀ x y, tile (b x) = tile (b y) → x = y
  handed : ∀ x, b x % 2 = hand x
  bound : Bounded b
  seams : Seams (linksFrom (slotCodes d)) b
  tour : ThroughAll d b

variable {b : Board} {d : Catalogue} {x y : Seat} {i j a e t k : Nat}

theorem direction_of (h : toward x y = some i) : i ∈ directions ∧ neighbour x i = y :=
  ⟨List.mem_of_find?_eq_some h,by simpa using List.find?_some h⟩

theorem mesh_at (passed : mesh = true) (x : Seat) (hi : i ∈ directions) :
    x ≠ neighbour x i ∧ toward x (neighbour x i) = some i ∧
      ∃ j, toward (neighbour x i) x = some j := by
  have c := List.all_eq_true.mp (List.all_eq_true.mp passed x (List.mem_finRange x)) i hi
  simpa [and_assoc,Option.isSome_iff_exists] using c

theorem each_tile (ok : Complete d b) (lt : t < 160) : ∃ x, tile (b x) = t := by
  let ts := allSeats.map (fun x => tile (b x))
  have once : ts.Nodup := by
    apply List.pairwise_map.mpr
    exact List.Pairwise.imp (fun h eq => h (ok.unique _ _ eq)) (List.nodup_finRange 160)
  by_cases h : t ∈ ts
  · obtain ⟨x,_,eq⟩ := List.mem_map.mp h
    exact ⟨x,eq⟩
  · have all : (t::ts) ⊆ List.range 160 := by
      intro u hu
      apply List.mem_range.mpr
      rcases List.mem_cons.mp hu with rfl|mem
      · exact lt
      obtain ⟨x,_,rfl⟩ := List.mem_map.mp mem
      have high := ok.bound x
      simp only [tile,Pose] at *
      omega
    have lim := (List.nodup_cons.mpr ⟨h,once⟩).length_le_of_subset all
    simp [ts,allSeats] at lim

theorem own (x : Seat) (p : Pose) (i : Nat) : side x p i / 3 = tile p := by
  unfold side tile
  omega

theorem small (ok : Complete d b) (x : Seat) (i : Nat) : side x (b x) i < 480 := by
  have h := ok.bound x
  have v := own x (b x) i
  simp only [tile,Pose] at *
  omega

theorem every_side (x : Seat) (p : Pose) (owner : tile p = a/3) :
    ∃ i ∈ directions, side x p i = a := by
  have h : side x p 0 = a ∨ side x p 1 = a ∨ side x p 2 = a := by
    simp only [side,tile,Pose,direction] at *
    split <;> omega
  rcases h with h|h|h
  · exact ⟨0,by decide,h⟩
  · exact ⟨1,by decide,h⟩
  · exact ⟨2,by decide,h⟩

theorem one_side {x : Seat} {p : Pose} (hi : i ∈ directions) (hj : j ∈ directions)
    (eq : side x p i = side x p j) : i = j := by
  have sm : i ≤ 2 ∧ j ≤ 2 := by simp [directions] at hi hj; omega
  simp only [side,Pose,direction] at eq
  split at eq <;> omega

-- Ordered, printed edge numbers. These are NOT board locations.
def Paired (b : Board) (a e : Nat) : Prop :=
  ∃ x y i j, toward x y = some i ∧ toward y x = some j ∧
    side x (b x) i = a ∧ side y (b y) j = e

theorem reverse (h : Paired b a e) : Paired b e a := by
  obtain ⟨x,y,i,j,hi,hj,rfl,rfl⟩ := h
  exact ⟨y,x,j,i,hj,hi,rfl,rfl⟩

theorem paired (ok : Complete d b) (geometry : mesh = true) (lim : a < 480) :
    ∃ e, Paired b a e := by
  obtain ⟨x,h⟩ := each_tile ok (show a/3 < 160 by omega)
  obtain ⟨i,hi,eq⟩ := every_side x (b x) h
  obtain ⟨_,forward,j,back⟩ := mesh_at geometry x hi
  exact ⟨_,x,_,i,j,forward,back,eq,rfl⟩

theorem one_mate (ok : Complete d b) (first : Paired b a e) (other : Paired b a k) : e = k := by
  obtain ⟨x,y,i,j,hi,hj,rfl,rfl⟩ := first
  obtain ⟨u,v,r,s,hr,hs,equal,rfl⟩ := other
  have same := ok.unique u x (by rw [← own u _ r,← own x _ i,equal])
  subst u
  have sideEq := one_side (direction_of hr).1 (direction_of hi).1 equal
  subst r
  have yy := (direction_of hr).2.symm.trans (direction_of hi).2
  subst v
  rw [Option.some.inj (hj.symm.trans hs)]

theorem one_seam (ok : Complete d b) (first : Paired b a e) (other : Paired b t k)
    (near : a/3 = t/3) (far : e/3 = k/3) : a = t := by
  obtain ⟨x,y,i,j,hi,hj,rfl,rfl⟩ := first
  obtain ⟨u,v,r,s,hr,_,rfl,rfl⟩ := other
  simp only [own] at near far
  have same := ok.unique x u near
  have also := ok.unique y v far
  subst u
  subst v
  rw [Option.some.inj (hi.symm.trans hr)]

def pairOnly (x y : Seat) (p q : Pose) : PartialBoard :=
  fun z => if z = x then some p else if z = y then some q else none

def loopsHere (d : Catalogue) (a e : Nat) (x : Seat) (i : Nat) : Bool :=
  let y := neighbour x i
  match toward y x with
  | none => false
  | some j =>
    let look := pairOnly x y (facePose x i a) (facePose y j e)
    (List.range 11).any fun k => closedAt d look 22 x (11*(a%3)+k)

-- A finite local implication for each directed adjacency in the actual
-- geometry. No orbit reduction, orientation transfer or reflection lemma
-- is involved. None of these checks is a new search opening.
def sealed (d : Catalogue) (a e : Nat) : Bool :=
  allSeats.all fun x => directions.all (loopsHere d a e x)

theorem room (x y : Seat) : ∃ z : Seat, z ≠ x ∧ z ≠ y := by
  by_cases zero : (0 : Seat) ≠ x ∧ (0 : Seat) ≠ y
  · exact ⟨0,zero⟩
  by_cases one : (1 : Seat) ≠ x ∧ (1 : Seat) ≠ y
  · exact ⟨1,one⟩
  simp only [Seat] at *
  exact ⟨2,by omega⟩

theorem unsealed (ok : Complete d b) (h : Paired b a e) : sealed d a e = false := by
  obtain ⟨x,y,i,j,hi,hj,rfl,rfl⟩ := h
  obtain ⟨inside,eq⟩ := direction_of hi
  apply Bool.eq_false_iff.mpr
  intro cut
  have test := List.all_eq_true.mp (List.all_eq_true.mp cut x (List.mem_finRange x)) i inside
  simp only [loopsHere,eq,hj,inverse_side (ok.handed _)] at test
  obtain ⟨k,_,closed⟩ := List.any_eq_true.mp test
  have sub : Restriction b (pairOnly x y (b x) (b y)) := by
    intro z p hz
    unfold pairOnly at hz
    split at hz
    · next same => subst z; exact Option.some.inj hz
    split at hz
    · next same => subst z; exact Option.some.inj hz
    · cases hz
  obtain ⟨z,hx,hy⟩ := room x y
  have missing : ∃ w, pairOnly x y (b x) (b y) w = none := ⟨z,by simp [pairOnly,hx,hy]⟩
  rw [no_short ok.tour sub missing] at closed
  cases closed

abbrev ListOfMates := Nat → List Nat
def Contains (b : Board) (possible : ListOfMates) :=
  ∀ a e, Paired b a e → e ∈ possible a

def initially (d : Catalogue) (possible : ListOfMates) : Bool :=
  let codes := slotCodes d
  (List.range 480).all fun a => (List.range 480).all fun e =>
    a/3 == e/3 || codes[a]!.1 != codes[e]!.2 || (possible a).contains e || sealed d a e

theorem initial_safe (ok : Complete d b) (geometry : mesh = true)
    {possible : ListOfMates} (passed : initially d possible = true) : Contains b possible := by
  intro a e h
  have safe := unsealed ok h
  obtain ⟨x,y,i,j,hi,hj,rfl,rfl⟩ := h
  obtain ⟨inside,eq⟩ := direction_of hi
  have diff : tile (b x) ≠ tile (b y) := by
    intro same
    exact (mesh_at geometry x inside).1 ((ok.unique _ _ same).trans eq.symm)
  have code := ok.seams x y
  simp only [linksFrom,hi,hj,beq_iff_eq] at code
  have test := List.all_eq_true.mp (List.all_eq_true.mp passed _ (List.mem_range.mpr (small ok x i)))
    _ (List.mem_range.mpr (small ok y j))
  simpa [own,diff,code,safe] using test

#print axioms initial_safe

-- Rebuild a proposed wide relation once. 'initially' checks every
-- omission from this proposal independently, including the opposite
-- direction. The short two-piece predictor is not a proof premise.
-- Use a value, not a partially applied function. Otherwise a compiled
-- application can rebuild the entire relation for each single lookup.
structure Cache where
  rows : Array (List Nat)

def Cache.lookup (c : Cache) (a : Nat) := c.rows[a]?.getD []
instance : CoeFun Cache (fun _ => Nat → List Nat) := ⟨Cache.lookup⟩

def cached (f : ListOfMates) : Cache :=
  ⟨Array.ofFn fun a : Fin 480 => f a.val⟩

theorem cached_at (f : ListOfMates) (lt : a < 480) : cached f a = f a := by
  simp [Cache.lookup,cached,lt]

def proposal (d : Catalogue) : Cache :=
  let codes := slotCodes d
  cached fun a => (List.range 480).filter fun e =>
    a/3 != e/3 && codes[a]!.1 == codes[e]!.2 && !sealedPair d a e

def compulsory (possible : ListOfMates) : List (Nat × Nat) :=
  (List.range 480).filterMap fun a =>
    match possible a with
    | [e] => some (a,e)
    | _ => none

def compatiblePair (a e t k : Nat) : Bool :=
  (a != t || e == k) && (a/3 != t/3 || e/3 != k/3 || a == t)

def prune (possible : ListOfMates) : Cache :=
  let pairs := compulsory possible
  cached fun a => (possible a).filter fun e =>
    pairs.all fun p =>
      compatiblePair a e p.1 p.2 && compatiblePair a e p.2 p.1 &&
      compatiblePair e a p.1 p.2 && compatiblePair e a p.2 p.1

theorem must (ok : Complete d b) (geometry : mesh = true)
    {possible : ListOfMates} (wide : Contains b possible) {p : Nat × Nat}
    (mem : p ∈ compulsory possible) : Paired b p.1 p.2 := by
  obtain ⟨a,ha,eq⟩ := List.mem_filterMap.mp mem
  obtain ⟨e,h⟩ := paired ok geometry (List.mem_range.mp ha)
  have candidate := wide _ _ h
  split at eq
  · rename_i k single
    simp only [single,List.mem_singleton] at candidate
    subst e
    cases eq
    exact h
  · cases eq

theorem compatible_pair (ok : Complete d b) (first : Paired b a e) (second : Paired b t k) :
    compatiblePair a e t k = true := by
  simp only [compatiblePair,Bool.and_eq_true,Bool.or_eq_true,bne_iff_ne,beq_iff_eq]
  constructor
  · by_cases eq : a = t
    · subst t; exact Or.inr (one_mate ok first second)
    · exact Or.inl eq
  · by_cases eq : a/3 = t/3
    · by_cases other : e/3 = k/3
      · exact Or.inr (one_seam ok first second eq other)
      · exact Or.inl (Or.inr other)
    · exact Or.inl (Or.inl eq)

theorem paired_small (ok : Complete d b) (h : Paired b a e) : a < 480 := by
  obtain ⟨x,_,i,_,_,_,rfl,_⟩ := h
  exact small ok x i

theorem prune_safe (ok : Complete d b) (geometry : mesh = true) {possible : ListOfMates}
    (wide : Contains b possible) : Contains b (prune possible) := by
  intro a e h
  simp only [prune,cached_at _ (paired_small ok h)]
  refine List.mem_filter.mpr ⟨wide a e h,List.all_eq_true.mpr ?_⟩
  intro p mem
  have req := must ok geometry wide mem
  simp [compatible_pair ok h req,compatible_pair ok h (reverse req),
        compatible_pair ok (reverse h) req,compatible_pair ok (reverse h) (reverse req)]

def within (d : Catalogue) (possible : ListOfMates) : Bool :=
  (List.range 480).all fun a => (possible a).all (d.screened[a]!.contains ·)

def certify (d : Catalogue) (possible : ListOfMates) : Nat → Bool
  | 0 => within d possible
  | n+1 => if within d possible then true else certify d (prune possible) n

def test (d : Catalogue) : Bool :=
  let possible := proposal d
  mesh && initially d possible && certify d possible 480

theorem screened (ok : Complete d b) (geometry : mesh = true) {possible : ListOfMates}
    (wide : Contains b possible) {n : Nat} (pass : certify d possible n = true) :
    Contains b (fun a => d.screened[a]!.toList) := by
  have done : ∀ f, Contains b f → within d f = true →
      Contains b (fun a => d.screened[a]!.toList) := by
    intro f all yes a e h
    have inside := List.all_eq_true.mp yes a (List.mem_range.mpr (paired_small ok h))
    exact Array.mem_def.mp (Array.contains_iff_mem.mp (List.all_eq_true.mp inside e (all a e h)))
  induction n generalizing possible with
  | zero => exact done possible wide pass
  | succ n ih =>
    simp only [certify] at pass
    split at pass
    · exact done possible wide (by assumption)
    · exact ih (prune_safe ok geometry wide) pass

theorem fits (ok : Complete d b) (passed : test d = true) (x y : Seat)
    (linked : (toward x y).isSome = true) : fit d x (b x) y (b y) = true := by
  simp only [test,Bool.and_eq_true] at passed
  obtain ⟨⟨geometry,checked⟩,final⟩ := passed
  have valid := screened ok geometry (initial_safe ok geometry checked) final
  obtain ⟨i,hi⟩ := Option.isSome_iff_exists.mp linked
  obtain ⟨inside,eq⟩ := direction_of hi
  obtain ⟨_,_,j,hj⟩ := mesh_at geometry x inside
  rw [eq] at hj
  simp only [fit,hi,hj,Array.contains_iff_mem]
  exact Array.mem_def.mpr (valid _ _ ⟨x,y,i,j,hi,hj,rfl,rfl⟩)

#print axioms fits

end Gold.Contacts
