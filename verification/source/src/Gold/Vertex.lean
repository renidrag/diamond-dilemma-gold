import Gold.Edges

/- Local certificates for the remaining claims before the ray pass.
   Test the actual painted paths and at most two other cells of one
   vertex. No solver arc table, path cache, or choice of future moves.
   A surviving local witness means only that this check cannot decide. -/
namespace Gold

def narrowGrid (prior : Seat → List Pose) (v : Grid) : Options :=
  Vector.ofFn fun x => (prior x).filter (hasPose v x)

def onRow (v : Options) (r : Row) : PartialBoard :=
  fun x => (claimed r x).or (forcedAt v x)

def pairsOK (d : Catalogue) (look : PartialBoard) (x : Seat) (p : Pose) :=
  [0,1,2].all fun i =>
    let y := neighbour x i
    match look y with
    | none => true
    | some q => fit d x p y q

def noCircuit (d : Catalogue) (look : PartialBoard) (x : Seat) (p : Pose) :=
  (List.range 33).all fun slot =>
    d.wiring[tile p]![slot]! == 33 || !closedAt d look (160*33) x slot

def localWitness (d : Catalogue) (v : Options) (r : Row) : Bool :=
  let look := onRow v r
  r.all (fun a => pairsOK d look a.1 a.2 && r.all (compatible a)) &&
  r.all (fun a => starAt d look a.1 a.2) &&
  (!(allSeats.any fun x => (look x).isNone) || r.all (fun a => noCircuit d look a.1 a.2))

def noWitness (d : Catalogue) (v : Options) (r : Row) : List Seat → Bool
  | [] => !localWitness d v r
  | y::ys => !localWitness d v r || v[y.val].all fun q => noWitness d v ((y,q)::r) ys

def around (v : Options) (x : Seat) (j : Nat) :=
  (leftSeat x j :: rightSeat x j :: (gap x j).map Prod.fst).filter fun y =>
    (forcedAt v y).isNone

def vertexCut (d : Catalogue) (v : Options) (x : Seat) (p : Pose) : Bool :=
  !localWitness d v [(x,p)] || [0,1,2].any fun j =>
    let rest := around v x j
    rest.length ≤ 2 && noWitness d v [(x,p)] rest

variable {d : Catalogue} {b : Board} {v : Options} {r : Row} {look : PartialBoard}

theorem narrowed_safe {out : Seat → List Pose} {grid : Grid}
    (live : ∀ x, b x ∈ out x) (kept : Kept b grid) : includes (narrowGrid out grid) b := by
  intro x
  simp only [narrowGrid,Vector.getElem_ofFn]
  exact List.mem_filter.mpr ⟨live x,kept x⟩

theorem rowRestriction (inc : includes v b) (h : Holds b r) :
    Restriction b (onRow v r) := by
  intro x p val
  cases src : claimed r x with
  | none => exact forced_actual inc x p (by simpa [onRow,src] using val)
  | some q => exact (claimed_actual h src).trans (by simpa [onRow,src] using val)

theorem pairs_actual (ok : Physical d b) (sub : Restriction b look) (x : Seat) :
    pairsOK d look x (b x) = true := by
  apply List.all_eq_true.mpr
  intro i hi
  dsimp only
  split
  · rfl
  · rename_i q h
    rw [← sub _ _ h]
    exact ok.joins _ _ (List.find?_isSome.mpr ⟨i,hi,by simp⟩)

theorem witnessed (ok : Physical d b) (inc : includes v b) (h : Holds b r) :
    localWitness d v r = true := by
  have sub := rowRestriction inc h
  refine Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨?_,?_⟩,?_⟩
  · refine List.all_eq_true.mpr fun a ha => Bool.and_eq_true_iff.mpr ⟨?_,List.all_eq_true.mpr ?_⟩
    · rw [← h a ha]; exact pairs_actual ok sub _
    · intro c hc
      unfold compatible
      split
      · rename_i same
        exact decide_eq_true (by rw [← h a ha,← h c hc,same])
      · rename_i diff
        apply decide_eq_true
        intro eq
        exact diff (ok.unique _ _ (by rw [h a ha,h c hc,eq]))
  · refine List.all_eq_true.mpr fun a ha => ?_
    rw [← h a ha]
    exact ok.stars _ sub _
  · apply Bool.or_eq_true_iff.mpr
    by_cases vacant : (allSeats.any fun x => (onRow v r x).isNone) = true
    · obtain ⟨x,_,hx⟩ := List.any_eq_true.mp vacant
      have no := ok.noShort _ sub ⟨x,Option.isNone_iff_eq_none.mp hx⟩
      right
      refine List.all_eq_true.mpr fun a _ => List.all_eq_true.mpr fun k _ => ?_
      simp [no]
    · left; simp [vacant]

theorem neverMissing (ok : Physical d b) (inc : includes v b)
    (h : Holds b r) (seats : List Seat) : noWitness d v r seats = false := by
  induction seats generalizing r with
  | nil => simp [noWitness,witnessed ok inc h]
  | cons y ys ih =>
    apply Bool.eq_false_iff.mpr
    simp only [noWitness,witnessed ok inc h,Bool.not_true,Bool.false_or]
    intro missing
    have bad := List.all_eq_true.mp missing (b y) (inc y)
    exact Bool.false_ne_true ((ih (add_actual h y)).symm.trans bad)

theorem vertex_safe (ok : Physical d b) (inc : includes v b) (x : Seat) :
    vertexCut d v x (b x) = false := by
  have actual : Holds b [(x,b x)] := add_actual (by simp [Holds]) _
  simp [vertexCut,witnessed ok inc actual,neverMissing ok inc actual]

#print axioms vertex_safe
end Gold

namespace Gold

-- For a failed trial with no target pose, inspect the entire recorded
-- kind of gap. Only this one vertex is local to the proof.
def closedVertex (d : Catalogue) (v : Options) : Bool :=
  allSeats.any fun x => (forcedAt v x).isSome && [0,1,2].any fun j =>
    let rest := around v x j
    rest.length ≤ 3 && noWitness d v [] rest

theorem closedVertex_safe {d : Catalogue} {b : Board} {v : Options}
    (ok : Physical d b) (inc : includes v b) : closedVertex d v = false := by
  have empty : Holds b [] := by simp [Holds]
  simp [closedVertex,neverMissing ok inc empty]

#print axioms closedVertex_safe
end Gold

namespace Gold

-- A last proof by contradiction for a *reported* earlier deletion.
-- Assume this pose alone, derive the resulting singleton consequences
-- and look for a stranded vertex or a premature circuit.
def assumeCut (d : Catalogue) (v : Options) (x : Seat) (p : Pose) :=
  let hypothesis := choose (fun y => v[y.val]) x p
  refuted d hypothesis 160 || closedVertex d (independent d hypothesis 160)

theorem assumeCut_safe {d : Catalogue} {b : Board} {v : Options}
    (ok : Physical d b) (inc : includes v b) (x : Seat) :
    assumeCut d v x (b x) = false := by
  have h : includes (choose (fun y => v[y.val]) x (b x)) b := by
    intro y
    simp only [choose,Vector.getElem_ofFn]
    split
    · rename_i eq
      change y = x at eq
      subst y
      simp
    · exact inc y
  simp only [assumeCut,refuted_sound ok h,
    closedVertex_safe ok (independent_safe ok h 160),Bool.or_self]

#print axioms assumeCut_safe
end Gold

namespace Gold

-- A finite proof by cases, only for a recorded exclusion whose local
-- proof was insufficient. No recursion into another split. The bound
-- applies to the whole menu. It cannot truncate the alternatives.
def oneSplit (d : Catalogue) (v : Options) (limit : Nat) :=
  allSeats.any fun x =>
    let ps := v[x.val]
    2 ≤ ps.length && ps.length ≤ limit && ps.all (assumeCut d v x)

theorem oneSplit_safe {d : Catalogue} {b : Board} {v : Options}
    (ok : Physical d b) (inc : includes v b) (limit : Nat) :
    oneSplit d v limit = false := by
  apply Bool.eq_false_iff.mpr
  intro h
  obtain ⟨x,_,all⟩ := List.any_eq_true.mp h
  have bad := List.all_eq_true.mp (Bool.and_eq_true_iff.mp all).2 (b x) (inc x)
  exact Bool.false_ne_true ((assumeCut_safe ok inc x).symm.trans bad)

def splitAfter (d : Catalogue) (v : Options) (x : Seat) (p : Pose) :=
  oneSplit d (independent d (choose (fun y => v[y.val]) x p) 160) 4

theorem splitAfter_safe {d : Catalogue} {b : Board} {v : Options}
    (ok : Physical d b) (inc : includes v b) (x : Seat) :
    splitAfter d v x (b x) = false := by
  have h : includes (choose (fun y => v[y.val]) x (b x)) b := by
    intro y
    simp only [choose,Vector.getElem_ofFn]
    split
    · rename_i eq
      change y = x at eq
      subst y
      simp
    · exact inc y
  exact oneSplit_safe ok (independent_safe ok h 160) 4

#print axioms oneSplit_safe
#print axioms splitAfter_safe
end Gold
