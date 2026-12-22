import Gold.LocalTree

/- Transfer a local proof from one face. Verify the map on the mesh
   itself, on every correctly handed pose, on printed side numbers
   and on frame bits. No symmetry of a search order is assumed. -/
namespace Gold.Transport
open Contacts Tour

abbrev Map := Seat → Seat
def port (g : Map) (x : Seat) (j : Nat) :=
  (toward (g x) (g (neighbour x j))).getD 3

def turn (g : Map) (x : Seat) (p : Pose) :=
  facePose x 0 (side (g x) p (port g x 0))

def pull (g : Map) (b : Board) : Board := fun x => turn g x (b (g x))

def rotation (g : Map) : Bool :=
  allSeats.all fun x =>
    (allSeats.all fun y => (g x != g y || x == y) &&
       (toward (g x) (g y)).isSome == (toward x y).isSome) &&
    (List.range 960).all fun p =>
      p%2 != hand (g x) ||
      let q := turn g x p
      q < 960 && q%2 == hand x && tile q == tile p && frame x q == frame (g x) p &&
        directions.all fun i => side x q i == side (g x) p (port g x i)

def covers (gs : List Map) :=
  gs.all rotation && allSeats.all fun x => gs.any fun g =>
    (allSeats.take 16).any (fun y => g y == x)

variable {d : Catalogue} {b : Board} {g : Map} {x y : Seat} {i j k : Nat}

structure Good (g : Map) (b : Board) : Prop where
  unique : ∀ x y, g x = g y → x = y
  adj : ∀ x y, (toward (g x) (g y)).isSome = (toward x y).isSome
  bound : ∀ x, pull g b x < 960
  handOK : ∀ x, pull g b x % 2 = hand x
  piece : ∀ x, tile (pull g b x) = tile (b (g x))
  key : ∀ x, frame x (pull g b x) = frame (g x) (b (g x))
  sideOK : ∀ x i, i ∈ directions →
    side x (pull g b x) i = side (g x) (b (g x)) (port g x i)

theorem good (valid : rotation g = true) (sol : Contacts.Complete d b) : Good g b := by
  have atX (x : Seat) := List.all_eq_true.mp valid x (List.mem_finRange x)
  have adj (x y : Seat) := by
    have h := atX x
    simp only [Bool.and_eq_true] at h
    exact List.all_eq_true.mp h.1 y (List.mem_finRange y)
  have pose (x : Seat) := by
    have h := atX x
    simp only [Bool.and_eq_true] at h
    have q := List.all_eq_true.mp h.2 _ (List.mem_range.mpr (sol.bound (g x)))
    simp only [sol.handed,bne_self_eq_false,Bool.false_or,Bool.and_eq_true,beq_iff_eq,
      decide_eq_true_eq,List.all_eq_true] at q
    exact q
  refine ⟨?_,?_,fun x => (pose x).1.1.1.1,fun x => (pose x).1.1.1.2,
    fun x => (pose x).1.1.2,fun x => (pose x).1.2,fun x => (pose x).2⟩
  · intro x y same
    have h := adj x y
    simp [same] at h
    exact h.1
  · intro x y
    have h := adj x y
    exact eq_of_beq ((Bool.and_eq_true _ _).mp h).2

theorem link (valid : Good g b) (hi : toward x y = some i) :
    ∃ j, toward (g x) (g y) = some j ∧ side x (pull g b x) i = side (g x) (b (g x)) j := by
  have existsPort : (toward (g x) (g y)).isSome = true := by rw [valid.adj,hi]; rfl
  obtain ⟨j,hj⟩ := Option.isSome_iff_exists.mp existsPort
  obtain ⟨inside,eq⟩ := direction_of hi
  exact ⟨j,hj,by rw [valid.sideOK x i inside]; simp only [port,eq,hj,Option.getD_some]⟩

theorem back (valid : Good g b) (hi : toward (g x) (g y) = some j) :
    ∃ i, toward x y = some i ∧ side x (pull g b x) i = side (g x) (b (g x)) j := by
  have yes : (toward x y).isSome = true := by rw [← valid.adj,hi]; rfl
  obtain ⟨i,inside⟩ := Option.isSome_iff_exists.mp yes
  obtain ⟨k,eq,code⟩ := link valid inside
  exact ⟨i,inside,by rw [code,Option.some.inj (eq.symm.trans hi)]⟩

theorem find_exit {p : Pose} (inside : i ∈ directions) (eq : side x p i % 3 = k) :
    [0,1,2].find? (fun j => side x p j % 3 == k) = some i := by
  have yes : ([0,1,2].find? (fun j => side x p j % 3 == k)).isSome = true :=
    List.find?_isSome.mpr ⟨i,inside,by simp [eq]⟩
  obtain ⟨j,hj⟩ := Option.isSome_iff_exists.mp yes
  have sides : side x p j % 3 = k := by simpa using List.find?_some hj
  have equal : side x p j = side x p i := by
    have h := (own x p j).trans (own x p i).symm
    omega
  exact hj.trans (congrArg some (one_side (List.mem_of_find?_eq_some hj) inside equal))

theorem board_seams (valid : Good g b) (sol : Contacts.Complete d b) :
    Seams (linksFrom (slotCodes d)) (pull g b) := by
  intro x y
  have h := sol.seams (g x) (g y)
  unfold linksFrom
  split
  · rename_i i j hi hj
    obtain ⟨u,a,s⟩ := link valid hi
    obtain ⟨v,c,t⟩ := link valid hj
    rw [s,t]
    simpa only [linksFrom,a,c] using h
  · rfl

theorem forwards_hop (geometry : mesh = true) (valid : Good g b)
    {z : Seat} {l : Nat} (h : hop d (full b) (g x,k) = some (z,l)) :
    ∃ y, g y = z ∧ hop d (full (pull g b)) (x,k) = some (y,l) := by
  simp only [hop,full] at h
  split at h
  · cases h
  rename_i s exitEq
  have sOK := List.mem_of_find?_eq_some exitEq
  have num : side (g x) (b (g x)) s % 3 = k/11 := by simpa using List.find?_some exitEq
  obtain ⟨_,go,t,rev⟩ := mesh_at geometry (g x) sOK
  have mapped : ∃ y, g y = neighbour (g x) s := by
    by_cases found : neighbour (g x) s ∈ allSeats.map g
    · obtain ⟨y,_,same⟩ := List.mem_map.mp found
      exact ⟨y,same⟩
    · have once : (allSeats.map g).Nodup :=
        List.pairwise_map.mpr (List.Pairwise.imp (fun h eq => h (valid.unique _ _ eq)) (List.nodup_finRange 160))
      have subset : (neighbour (g x) s :: allSeats.map g) ⊆ allSeats :=
        fun _ _ => List.mem_finRange _
      have lim := (List.nodup_cons.mpr ⟨found,once⟩).length_le_of_subset subset
      simp [allSeats] at lim
  obtain ⟨y,e⟩ := mapped
  rw [← e] at go rev
  obtain ⟨i,hi,first⟩ := back valid go
  obtain ⟨j,hj,second⟩ := back valid rev
  have send := find_exit (direction_of hi).1 (by rw [first,num] : side x (pull g b x) i %3 = k/11)
  have land : landing d (x,k) i (pull g b y) = (y,(landing d (g x,k) s (b (g y))).2) := by
    have label : pull g b y/6 = b (g y)/6 := valid.piece y
    simp only [landing,(direction_of hi).2,hj,← e,rev,Option.get!_some,second,label]
  rw [← e] at h
  split at h
  · cases h
  rename_i live
  have same := Option.some.inj h
  refine ⟨y,?_,?_⟩
  · have eq := congrArg Prod.fst same
    exact e.trans eq
  · have dest := congrArg Prod.snd same
    simp only [hop,full,send,(direction_of hi).2,land]
    rw [ite_eq_right live]
    exact congrArg some (Prod.ext rfl dest)

theorem forwards_walk (geometry : mesh = true) (valid : Good g b) {z : Seat} {l n : Nat}
    (h : walk d b (g x,k) n = some (z,l)) :
    ∃ y, g y = z ∧ walk d (pull g b) (x,k) n = some (y,l) := by
  induction n generalizing z l with
  | zero =>
    simp only [walk,Option.some.injEq,Prod.mk.injEq] at h
    exact ⟨x,h.1,by rw [← h.2];rfl⟩
  | succ n ih =>
    rw [walk] at h ⊢
    cases src : walk d b (g x,k) n with
    | none => simp [src] at h
    | some p =>
      obtain ⟨u,t⟩ := p
      obtain ⟨v,rfl,q⟩ := ih src
      simp only [src,Option.bind_some] at h
      obtain ⟨y,eq,hit⟩ := forwards_hop geometry valid h
      exact ⟨y,eq,by rw [q]; exact hit⟩

theorem complete (geometry : mesh = true) (valid : Good g b) (sol : Contacts.Complete d b) :
    Contacts.Complete d (pull g b) := by
  refine ⟨?_,valid.handOK,valid.bound,board_seams valid sol,?_⟩
  · intro x y same
    rw [valid.piece,valid.piece] at same
    exact valid.unique x y (sol.unique _ _ same)
  · rintro ⟨x,k⟩ printed y
    have trueSlot : Printed d b (g x,k) := by
      have label : pull g b x / 6 = b (g x) / 6 := valid.piece x
      simpa only [Printed,label] using printed
    obtain ⟨n,j,arrive⟩ := sol.tour _ trueSlot (g y)
    obtain ⟨u,eq,hit⟩ := forwards_walk geometry valid arrive
    rw [valid.unique _ _ eq] at hit
    exact ⟨n,j,hit⟩

#print axioms complete

end Gold.Transport
