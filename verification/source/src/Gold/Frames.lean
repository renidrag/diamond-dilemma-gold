import Gold.Transport

/- Keep the three neighbouring edge numbers in printed order. They
   are the same after a proper rotation, even on the lower cone. -/
namespace Gold.Frames
open Contacts LocalTree

def select (a e u j : Nat) := if j == 0 then a else if j == 1 then e else u
def seen (b : Board) (x : Seat) (i : Nat) :=
  let y := neighbour x i
  side y (b y) (toward y x).get!

def Describes (b : Board) (x : Seat) (a e u : Nat) :=
  ∀ i, i ∈ directions → select a e u (side x (b x) i%3) = seen b x i

def registered (d : Catalogue) : Bool :=
  (List.range 480).all fun t => d.screened[t]!.toList.all (d.mates[t]!.contains ·)

def member (d : Catalogue) (t a e u j : Nat) :=
  select a e u j ∈ d.mates[3*t+j]!.toList

def index (d : Catalogue) (t a e u j : Nat) :=
  d.mates[3*t+j]!.idxOf (select a e u j)

def mask (d : Catalogue) (t a e u : Nat) : Nat :=
  let r := index d t a e u
  Stars.mask d t (r 0) (r 1) (r 2)

def Allowed (d : Catalogue) (b : Board) :=
  ∀ x a e u, Describes b x a e u →
    (mask d (tile (b x)) a e u).testBit (frame x (b x)) = true

variable {d : Catalogue} {b : Board} {x : Seat} {a e u j : Nat}

theorem side_exists (x : Seat) (p j : Nat) (small : j < 3) :
    ∃ i ∈ directions, side x p i%3 = j := by
  have div (v : Nat) : v = (3*v+j)/3 := by omega
  obtain ⟨i,hi,eq⟩ := every_side x p (div (tile p))
  exact ⟨i,hi,by rw [eq]; omega⟩

theorem description (b : Board) (x : Seat) : ∃ a e u, Describes b x a e u := by
  obtain ⟨i,hi,v₀⟩ := side_exists x (b x) 0 (by decide)
  obtain ⟨j,hj,v₁⟩ := side_exists x (b x) 1 (by decide)
  obtain ⟨k,hk,v₂⟩ := side_exists x (b x) 2 (by decide)
  refine ⟨seen b x i,seen b x j,seen b x k,?_⟩
  intro l hl
  have one (t : Nat) (ht : t ∈ directions)
      (slot : side x (b x) t%3 = side x (b x) l%3) : t = l := by
    have h := (own x (b x) t).trans (own x (b x) l).symm
    exact one_side (x := x) (p := b x) ht hl (by omega)
  have cases : side x (b x) l%3 = 0 ∨ side x (b x) l%3 = 1 ∨ side x (b x) l%3 = 2 := by omega
  rcases cases with h|h|h
  · rw [h,one i hi (v₀.trans h.symm)]; rfl
  · rw [h,one j hj (v₁.trans h.symm)]; rfl
  · rw [h,one k hk (v₂.trans h.symm)]; rfl

theorem true_star (ok : Contacts.Complete d b) (h : Describes b x a e u) :
    Holds b (startRow x (b x) a e u) := by
  intro z mem
  rcases List.mem_cons.mp mem with head|arm
  · subst z; rfl
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp arm
  change b (neighbour x i) = facePose (neighbour x i) (toward (neighbour x i) x).get!
    (select a e u (side x (b x) i%3))
  rw [h i hi]
  exact (inverse_side (ok.handed _) _).symm

theorem registered_member (ok : Contacts.Complete d b) (checked : test d = true)
    (reg : registered d = true) (h : Describes b x a e u) (sm : j < 3) :
    member d (tile (b x)) a e u j := by
  obtain ⟨i,inside,pos⟩ := side_exists x (b x) j sm
  have geo : mesh = true := by simp only [test,Bool.and_eq_true] at checked; exact checked.1.1
  obtain ⟨_,f,l,rev⟩ := mesh_at geo x inside
  have hit := Ring.on_edge ok checked f rev
  have stored := List.all_eq_true.mp (List.all_eq_true.mp reg _ (List.mem_range.mpr (small ok x i))) _ hit
  have sideEq : 3*tile (b x)+j = side x (b x) i := by
    rw [← own x _ i,← pos,Nat.div_add_mod]
  have actual := h i inside
  simp only [seen,pos,rev,Option.get!_some] at actual
  unfold member
  rw [sideEq,actual]
  exact Array.mem_def.mp (Array.contains_iff_mem.mp stored)

theorem rotate {g : Transport.Map} (geometry : mesh = true) (valid : Transport.Good g b)
    (h : Describes b (g x) a e u) : Describes (Transport.pull g b) x a e u := by
  intro i inside
  obtain ⟨_,f,j,r⟩ := mesh_at geometry x inside
  obtain ⟨s,hs,first⟩ := Transport.link valid f
  obtain ⟨t,ht,other⟩ := Transport.link valid r
  obtain ⟨sm,eq⟩ := direction_of hs
  rw [first,h s sm]
  simp only [seen,eq,ht,r,Option.get!_some,other]

def Ready (b : Board) (x : Seat) (rank : Nat → Nat) (r : Stars.Axis) (is : List Nat) :=
  r.size = 3 ∧ ∀ j, j < 3 → r[j]! = rank j ∨ ∃ i ∈ is, side x (b x) i%3 = j

theorem ready_step {rank : Nat → Nat} {r : Stars.Axis} {is : List Nat} {i k : Nat}
    (h : Ready b x rank r (i::is)) (eq : k = rank (side x (b x) i%3)) :
    Ready b x rank (r.set! (side x (b x) i%3) k) is := by
  refine ⟨by simp [h.1],?_⟩
  intro j hj
  rw [Stars.cell _ h.1 _ _ j hj]
  split
  · next hit => exact Or.inl (eq.trans (congrArg rank hit))
  next miss =>
    rcases h.2 j hj with haveIt|⟨s,mem,key⟩
    · exact Or.inl haveIt
    rcases List.mem_cons.mp mem with rfl|inside
    · contradiction
    · exact Or.inr ⟨s,inside,key⟩

theorem read_all (h : Describes b x a e u) (reg : ∀ j, j < 3 → member d (tile (b x)) a e u j)
    (live : (mask d (tile (b x)) a e u).testBit (frame x (b x)) = true)
    (r sizes : Stars.Axis) (is : List Nat) (dirs : is ⊆ directions)
    (wide : Stars.Width d x (b x) sizes is = true)
    (ready : Ready b x (index d (tile (b x)) a e u) r is) :
    Stars.readStar d x (b x) (Tour.full b) r sizes is = true := by
  induction is generalizing r sizes with
  | nil =>
    have full (j : Nat) (sm : j < 3) : r[j]! = index d (tile (b x)) a e u j := by
      simpa using ready.2 j sm
    simp only [Stars.Width,List.foldl_nil,Bool.and_eq_true,beq_iff_eq] at wide
    simp only [Stars.readStar,List.forIn_nil,pure,Stars.finish,wide.1,wide.2,
      full 0 (by decide),full 1 (by decide),full 2 (by decide)]
    exact live
  | cons i is ih =>
    let edge := side x (b x) i
    let k := d.mates[edge]!.idxOf (seen b x i)
    have code : 3*tile (b x) + edge%3 = edge := by
      rw [← own x _ i]; exact Nat.div_add_mod edge 3
    have same : select a e u (edge%3) = seen b x i := h i (dirs List.mem_cons_self)
    have eq : k = index d (tile (b x)) a e u (edge%3) := by
      unfold index
      rw [code,same]
    have inside := reg (edge%3) (by omega)
    unfold member at inside
    rw [code,same] at inside
    have ne := Nat.ne_of_lt (Array.idxOf_lt_size_iff.mpr (Array.mem_def.mpr inside))
    simp only [edge,seen] at ne
    rw [Stars.move]
    simp only [Stars.fill,Tour.full,beq_iff_eq,ite_eq_right ne]
    exact ih _ _ (fun _ m => dirs (List.mem_cons_of_mem _ m)) wide (ready_step ready eq)

theorem full_stars (ok : Contacts.Complete d b) (checked : test d = true)
    (reg : registered d = true) (width : Stars.widths d = true)
    (live : Allowed d b) : Survival.FullStars d b := by
  intro x
  obtain ⟨a,e,u,h⟩ := description b x
  have shape := List.all_eq_true.mp (List.all_eq_true.mp width x (List.mem_finRange x))
    _ (List.mem_range.mpr (ok.bound x))
  rw [Stars.original]
  exact read_all h (fun _ sm => registered_member ok checked reg h sm) (live x a e u h)
    _ _ _ (fun _ m => m) shape ⟨rfl,fun j sm => .inr (side_exists _ _ j sm)⟩

#print axioms full_stars

end Gold.Frames
