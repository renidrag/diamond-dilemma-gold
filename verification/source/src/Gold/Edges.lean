import Gold.Early

/- Offline checking of recorded, ordered edge exclusions. Never change
   an option unless the worker actually removed that option. A failed
   proof leaves the option in the checker for every later question.
   In particular, the final worker masks cannot justify each other. -/
namespace Gold

abbrev Grid := Array Nat

def slotWord (x : Seat) (p : Pose) := 15*x.val + p/64
def hasPose (v : Grid) (x : Seat) (p : Pose) :=
  (v[slotWord x p]?.getD 0).testBit (p%64)

def Kept (b : Board) (v : Grid) := ∀ y, hasPose v y (b y) = true

def sideSupport (d : Catalogue) (v : Grid) (x : Seat) (p : Pose) (i : Nat) : Bool :=
  let y := neighbour x i
  match toward x y, toward y x with
  | some a,some j =>
    d.screened[side x p a]!.any fun e => hasPose v y (facePose y j e)
  | _,_ => true

def unopposed (d : Catalogue) (v : Grid) (x : Seat) (p : Pose) :=
  [0,1,2].all (sideSupport d v x p)

def justifiedBits (d : Catalogue) (v : Grid) (x : Seat) (j w : Nat) : Nat :=
  combine (List.range 64) fun k =>
    if w.testBit k && !unopposed d v x (64*j+k) then 2^k else 0

def resolveWord (d : Catalogue) (v : Grid) (x : Seat) (j w : Nat) :=
  let justified := justifiedBits d v x j w
  v.modify (15*x.val+j) fun old => without old justified

variable {b : Board} {d : Catalogue} {v : Grid}

theorem unopposed_actual (ok : Physical d b) (kept : Kept b v) (x : Seat) :
    unopposed d v x (b x) = true := by
  apply List.all_eq_true.mpr
  intro i hi
  simp only [sideSupport]
  split
  · rename_i a j ha hj
    have good := ok.joins x (neighbour x i) (by simp [ha])
    simp only [fit,ha,hj,Array.contains_iff_mem] at good
    obtain ⟨index,bound,eq⟩ := List.getElem_of_mem (Array.mem_def.mp good)
    apply Array.any_eq_true.mpr
    refine ⟨index,by simpa using bound,?_⟩
    simp only [Array.getElem_toList] at eq
    rw [eq,inverse_side (ok.handed _)]
    exact kept _
  · rfl

theorem resolved_safe (ok : Physical d b) (kept : Kept b v) (bounded : ∀ x, b x < 960)
    {j : Nat} (small : j < 15)
    (x : Seat) (w : Nat) : Kept b (resolveWord d v x j w) := by
  intro y
  have before := kept y
  simp only [hasPose] at before
  simp only [hasPose,resolveWord,Array.getElem?_modify]
  split
  · rename_i same
    have high : b y < 960 := bounded y
    unfold slotWord at same
    have xy : x = y := Fin.ext (by simp only [Pose] at *; omega)
    subst y
    cases src : v[slotWord x (b x)]? with
    | none => simp [src] at before
    | some old =>
      simp only [src,Option.getD_some] at before
      apply (without_bit ..).mpr
      refine ⟨before,Bool.eq_false_iff.mpr ?_⟩
      intro bad
      obtain ⟨k,_,fail⟩ := combine_bit.mp bad
      split at fail
      · rename_i claimed
        rw [Nat.testBit_two_pow,decide_eq_true_eq] at fail
        have whole : 64*j+k = b x := by simp only [Pose] at *; omega
        simp [whole,unopposed_actual ok kept] at claimed
      · simp at fail
  · exact before

end Gold

namespace Gold

structure Edit where
  x : Seat
  j : Fin 15
  removed : Nat

def replayWord (d : Catalogue) (v : Grid) (e : Edit) :=
  resolveWord d v e.x e.j.val e.removed

theorem replayWords_safe {b : Board} {d : Catalogue} {v : Grid}
    (ok : Physical d b) (kept : Kept b v) (bounded : ∀ x, b x < 960) (steps : List Edit) :
    Kept b (steps.foldl (replayWord d) v) := by
  induction steps generalizing v with
  | nil => exact kept
  | cons a _ ih => exact ih (resolved_safe ok kept bounded a.j.isLt a.x a.removed)

def independent (d : Catalogue) (v : Options) : Nat → Options
  | 0 => v
  | n+1 =>
    let next := tighten d v
    if next == v then v else independent d next n

theorem independent_safe {b : Board} {d : Catalogue} {v : Options}
    (ok : Physical d b) (inc : includes v b) (n : Nat) :
    includes (independent d v n) b := by
  induction n generalizing v with
  | zero => exact inc
  | succ n ih =>
    simp only [independent]
    split
    · exact inc
    · exact ih (tighten_safe ok inc)

#print axioms replayWords_safe
#print axioms independent_safe
end Gold
