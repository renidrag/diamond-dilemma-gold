import Gold.Stock
import Gold.Physics

/- The physical interface is independent of which menus a search state
   happens to have, and contains no claim about contact generation,
   filtering, spending or candidate counts. These premises are necessary
   conditions on a complete Gold board, not a definition of a solution. -/
namespace Gold

def Restriction (b : Board) (look : PartialBoard) :=
  ∀ x p, look x = some p → b x = p

structure Physical (d : Catalogue) (b : Board) : Prop where
  unique : ∀ x y, tile (b x) = tile (b y) → x = y
  handed : ∀ x, b x % 2 = hand x
  joins : ∀ x y, (toward x y).isSome = true → fit d x (b x) y (b y) = true
  stars : ∀ look, Restriction b look → ∀ x, starAt d look x (b x) = true
  fans : ∀ y j, j ∈ [0,1,2] → ∀ g, fan d y (b y) j (b (leftSeat y j)) (b (rightSeat y j)) =
    some g → Covers b g
  noShort : ∀ look, Restriction b look → (∃ x, look x = none) →
    ∀ limit x k, closedAt d look limit x k = false

structure Incoming (m : Snapshot) (b : Board) : Prop where
  length : m.dom.size = 160
  fixed : Restriction b (fun x => m.fixed[x.val]!)
  allowed : ∀ x, validBit m.dom[x.val]! (b x) = true

variable {d : Catalogue} {b : Board} {m : Snapshot} {r : Row}

theorem members_of_bit {p : Nat} {bits : Bits} (h : validBit bits p = true) :
    p ∈ members bits := by
  simp only [validBit,Bool.and_eq_true,decide_eq_true_eq] at h
  have bound : p < 960 := h.1
  have nz : bits[p/64]! ≠ 0 := by
    intro eq
    have t := h.2
    simp [eq] at t
  refine List.mem_flatMap.mpr ⟨p/64,List.mem_range.mpr (by omega),?_⟩
  simp only [nz,ite_false]
  refine List.mem_filterMap.mpr ⟨p%64,List.mem_range.mpr (by omega),?_⟩
  simp only [h.2,ite_true,Option.some.injEq]
  rw [Nat.add_comm, Nat.mod_add_div]

theorem inverse_side {x : Seat} {p : Nat} (valid : p%2 = hand x) (s : Nat) :
    facePose x s (side x p s) = p := by
  unfold facePose side direction
  split
  all_goals simp only [Pose] at *
  all_goals omega

theorem claimed_actual (hr : Holds b r) {x : Seat} {p : Pose} (h : claimed r x = some p) :
    b x = p := by
  obtain ⟨u,v,eq,_⟩ := List.lookup_eq_some_iff.mp h
  exact hr (x,p) (by simp [eq])

theorem restrict_actual (start : Incoming m b) (hr : Holds b r) :
    Restriction b (placed m r) := by
  intro x p h
  cases val : claimed r x with
  | none => exact start.fixed x p (by simpa [placed,val] using h)
  | some q =>
    have eq : q = p := by simpa [placed,val] using h
    exact (claimed_actual hr val).trans eq

theorem add_actual (hr : Holds b r) (x : Seat) : Holds b ((x,b x)::r) := by
  intro v h
  rcases List.mem_cons.mp h with eq | mem
  · subst v; rfl
  · exact hr _ mem

theorem actual_corners (ok : Physical d b) (start : Incoming m b) (hr : Holds b r)
    (y z : Seat) : AllCovered b (cornerChoices d m r y (b y) z) := by
  intro g h
  obtain ⟨j,hj,hg⟩ := List.mem_filterMap.mp h
  unfold cornerAt at hg
  split at hg
  · contradiction
  · split at hg
    · rename_i u v left right
      have agrees := restrict_actual start hr
      apply ok.fans y j hj
      rw [agrees _ _ left,agrees _ _ right]
      exact hg
    · contradiction

theorem actual_adjacent (ok : Physical d b) (hr : Holds b r) (y z : Seat) :
    [0,1,2].all (adjacent d r y z (b z)) = true := by
  apply List.all_eq_true.mpr
  intro i hi
  have has : (toward z (neighbour z i)).isSome = true :=
    List.find?_isSome.mpr ⟨i,hi,by simp⟩
  simp only [adjacent]
  split
  · rfl
  · split
    · rfl
    · rename_i _ h
      rw [← claimed_actual hr h]
      exact ok.joins _ _ has

end Gold

namespace Gold

variable {d : Catalogue} {b : Board} {m : Snapshot} {r : Row}

theorem contact_actual (ok : Physical d b) (start : Incoming m b) (hr : Holds b r)
    {y z : Seat} {cs : List Choice} (h : contact d m r y z = some cs) :
    ∃ c ∈ cs, c.pose = b z ∧ AllCovered b c.corners := by
  unfold contact at h
  split at h
  · rename_i s t p front back owner vacant
    have pos := claimed_actual hr owner
    subst p
    have aligned := ok.joins y z (by simp [front])
    simp only [fit,front,back,Array.contains_iff_mem] at aligned
    have valid := inverse_side (ok.handed z) t
    have openStar : star d m ((z,b z)::r) y (b y) = true :=
      ok.stars _ (restrict_actual start (add_actual hr z)) y
    let actual : Choice := ⟨b z,cornerChoices d m ((z,b z)::r) y (b y) z⟩
    cases h
    refine ⟨actual, List.mem_filterMap.mpr ⟨side z (b z) t,Array.mem_def.mp aligned,?_⟩,
      rfl,actual_corners ok start (add_actual hr z) y z⟩
    simp [propose,valid,start.allowed z,actual_adjacent ok hr y z,openStar,actual]
  · contradiction

theorem possible (ok : Physical d b) (start : Incoming m b) (hr : Holds b r)
    (why : Reason) : impossible d m r why = false := by
  have sub := restrict_actual start hr
  cases why with
  | seam x y =>
    simp only [impossible]
    split
    · rename_i p q h k
      rw [← claimed_actual hr h, ← claimed_actual hr k]
      by_cases adj : (toward x y).isSome = true
      · simp [ok.joins x y adj]
      · simp [adj]
    · rfl
  | star =>
    apply List.any_eq_false.mpr
    rintro ⟨x,p⟩ hv
    have eq : b x = p := hr (x,p) hv
    simp [star, ← eq,ok.stars _ sub x]
  | loop =>
    apply Bool.eq_false_iff.mpr
    intro fail
    simp only [impossible,Bool.and_eq_true,List.any_eq_true] at fail
    obtain ⟨⟨y,_,absent⟩,⟨x,p⟩,_,k,_,_,loop⟩ := fail
    have vacant := Option.isNone_iff_eq_none.mp absent
    have opened := ok.noShort _ sub ⟨y,vacant⟩ ((m.count+r.length)*33) x k
    exact Bool.false_ne_true (opened.symm.trans loop)

theorem physical_real (ok : Physical d b) (start : Incoming m b) : Real (facts d m) b := by
  refine ⟨ok.unique,?_,fun _ _ _ _ hr h => contact_actual ok start hr h,
    fun _ why hr => possible ok start hr why⟩
  intro x
  have arr : x.val < m.dom.size := by rw [start.length]; exact x.isLt
  simpa [facts,arr] using members_of_bit (start.allowed x)

theorem physical_sound {edge : Link} {cs : List Certificate} {gs : Blocks}
    {ops : List Op} {out : Result}
    (ok : Physical d b) (start : Incoming m b) (seams : Seams edge b)
    (accepted : verify (facts d m) edge cs gs ops out = true) :
    Survives b out := verify_sound (physical_real ok start) seams accepted

#print axioms physical_sound
end Gold
