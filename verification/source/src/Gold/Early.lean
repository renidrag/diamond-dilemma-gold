import Gold.Laws

/- Standalone second opinion for attempted children that never reached
   quick_commitments. Use the verified *parent output*, not a child's
   assignments, masks, explanations or counters. No alternative search.
   Iterate only consequences of singletons, in a finite number of rounds.
   Exhausting this budget never certifies a rejection. -/
namespace Gold

abbrev Options := Vector (List Pose) 160

def includes (v : Options) (b : Board) := ∀ x : Seat, b x ∈ v[x.val]

def choose (out : Seat → List Pose) (x : Seat) (p : Pose) : Options :=
  Vector.ofFn (fun y => if y = x then [p] else out y)

def forcedAt (v : Options) (x : Seat) : Option Pose :=
  match v[x.val] with
  | [p] => some p
  | _ => none

def addAt (look : PartialBoard) (x : Seat) (p : Pose) : PartialBoard :=
  fun y => if y = x then some p else look y

def occupied (v : Options) : Row :=
  allSeats.filterMap (fun x => (forcedAt v x).map (x,·))

def possibleCorner (d : Catalogue) (v : Options) (look : PartialBoard)
    (x : Seat) (p : Pose) (j : Nat) : Bool :=
  match look (leftSeat x j),look (rightSeat x j) with
  | some u,some w =>
    match fan d x p j u w with
    | none => true
    | some g => g.any fun r => r.all fun pair => (v[pair.1.val]).contains pair.2
  | _,_ => true

def localOK (d : Catalogue) (v : Options) (look : PartialBoard) (x : Seat) (p : Pose) :=
  starAt d look x p && [0,1,2].all (possibleCorner d v look x p)

def nearby (d : Catalogue) (v : Options) (look : PartialBoard) (x : Seat) (p : Pose) (i : Nat) :=
  let y := neighbour x i
  match look y with
  | none => true
  | some q => fit d x p y q && localOK d v look y q

def plausible (d : Catalogue) (v : Options) (paid : Row) (x : Seat) (p : Pose) :=
  let look := addAt (forcedAt v) x p
  paid.all (compatible (x,p)) &&
  (if [0,1,2].any (fun i => (look (neighbour x i)).isSome) then
     localOK d v look x p && [0,1,2].all (nearby d v look x p)
   else true)

def tighten (d : Catalogue) (v : Options) : Options :=
  let paid := occupied v
  Vector.ofFn fun x => (v[x.val]).filter (plausible d v paid x)

def deadEnd (d : Catalogue) (v : Options) :=
  let placedOnly := occupied v
  (allSeats.any fun x => v[x.val].isEmpty) ||
  (allSeats.any (fun x => (forcedAt v x).isNone) && placedOnly.any fun (x,p) =>
    (List.range 33).any fun k => d.wiring[tile p]![k]! != 33 &&
      closedAt d (forcedAt v) (placedOnly.length*33) x k)

-- An actual, finite chain is the only authority to reject. Stalling
-- signals uncertainty. No assumption of a fixed point is needed.
def refuted (d : Catalogue) (v : Options) : Nat → Bool
  | 0 => deadEnd d v
  | n+1 =>
    deadEnd d v || (let next := tighten d v
                    if next == v then false else refuted d next n)

variable {d : Catalogue} {b : Board} {v : Options} {look : PartialBoard}

theorem forced_actual (inc : includes v b) : Restriction b (forcedAt v) := by
  intro x p h
  have mem := inc x
  simp only [forcedAt] at h
  split at h
  · rename_i q eq
    rw [eq,List.mem_singleton] at mem
    cases h
    exact mem
  · contradiction

theorem occupied_actual (inc : includes v b) : Holds b (occupied v) := by
  intro pair h
  obtain ⟨x,_,eq⟩ := List.mem_filterMap.mp h
  cases val : forcedAt v x with
  | none => simp [val] at eq
  | some p =>
    simp only [val,Option.map_some,Option.some.injEq] at eq
    subst pair
    exact forced_actual inc _ _ val

theorem corners_possible (ok : Physical d b) (inc : includes v b) (sub : Restriction b look)
    (x : Seat) : [0,1,2].all (possibleCorner d v look x (b x)) = true := by
  apply List.all_eq_true.mpr
  intro i hi
  simp only [possibleCorner]
  split
  · rename_i u w hu hw
    split
    · rfl
    · rename_i g hg
      rw [← sub _ _ hu,← sub _ _ hw] at hg
      obtain ⟨r,mem,real⟩ := ok.fans x i hi g hg
      refine List.any_eq_true.mpr ⟨r,mem,List.all_eq_true.mpr ?_⟩
      intro a ha
      rw [← real a ha]
      simpa using inc a.1
  · rfl

theorem local_actual (ok : Physical d b) (inc : includes v b)
    (sub : Restriction b look) (x : Seat) : localOK d v look x (b x) = true :=
  Bool.and_eq_true_iff.mpr ⟨ok.stars _ sub _,corners_possible ok inc sub x⟩

theorem plausible_actual (ok : Physical d b) (inc : includes v b) (x : Seat) :
    plausible d v (occupied v) x (b x) = true := by
  have sub : Restriction b (addAt (forcedAt v) x (b x)) := by
    intro y q h
    unfold addAt at h
    split at h
    · rename_i eq
      subst y
      cases h
      rfl
    · exact forced_actual inc _ _ h
  apply Bool.and_eq_true_iff.mpr
  constructor
  · refine List.all_eq_true.mpr ?_
    intro a ha
    have eq := occupied_actual inc a ha
    unfold compatible
    split
    · rename_i e
      exact decide_eq_true (by change b x = a.2; rwa [show x = a.1 from e])
    · rename_i ne
      apply decide_eq_true
      intro same
      exact ne (ok.unique x a.1 (by rw [eq]; exact same))
  · split
    · refine Bool.and_eq_true_iff.mpr ⟨local_actual ok inc sub _,List.all_eq_true.mpr ?_⟩
      intro i hi
      simp only [nearby]
      split
      · rfl
      · rename_i q h
        rw [← sub _ _ h]
        have adj : (toward x (neighbour x i)).isSome = true :=
          List.find?_isSome.mpr ⟨i,hi,by simp⟩
        exact Bool.and_eq_true_iff.mpr ⟨ok.joins _ _ adj,local_actual ok inc sub _⟩
    · rfl

theorem tighten_safe (ok : Physical d b) (inc : includes v b) :
    includes (tighten d v) b := by
  intro x
  simp only [tighten,Vector.getElem_ofFn]
  exact List.mem_filter.mpr ⟨inc x,plausible_actual ok inc x⟩

theorem not_dead (ok : Physical d b) (inc : includes v b) :
    deadEnd d v = false := by
  apply Bool.eq_false_iff.mpr
  intro h
  simp only [deadEnd,Bool.or_eq_true,Bool.and_eq_true,List.any_eq_true] at h
  rcases h with ⟨x,_,empty⟩ | ⟨⟨y,_,vacant⟩, ⟨x,p⟩,_,k,_,_,close⟩
  · have yes := inc x
    simp [List.isEmpty_iff.mp empty] at yes
  · have absent := Option.isNone_iff_eq_none.mp vacant
    have opened := ok.noShort _ (forced_actual inc) ⟨y,absent⟩ ((occupied v).length*33) x k
    exact Bool.false_ne_true (opened.symm.trans close)

theorem refuted_sound (ok : Physical d b) (inc : includes v b) (n : Nat) :
    refuted d v n = false := by
  induction n generalizing v with
  | zero => exact not_dead ok inc
  | succ n ih =>
    simp only [refuted,not_dead ok inc,Bool.false_or]
    split
    · rfl
    · exact ih (tighten_safe ok inc)

theorem prior_rejection {out : Seat → List Pose} {x : Seat} {p : Pose} {n : Nat}
    (ok : Physical d b) (present : ∀ y, b y ∈ out y)
    (cert : refuted d (choose out x p) n = true) : b x ≠ p := by
  intro eq
  have inc : includes (choose out x p) b := by
    intro y
    simp only [choose,Vector.getElem_ofFn]
    split
    · rename_i e; change y = x at e; subst y; exact List.mem_singleton.mpr eq
    · exact present y
  exact Bool.false_ne_true ((refuted_sound ok inc n).symm.trans cert)

#print axioms prior_rejection
end Gold

namespace Gold

-- The worker claims some additional seats became fixed before the
-- conditional call. For each such claim independently eliminate its
-- alternatives against already established singletons. Claims awaiting
-- justification may not contribute to their own proof.
def justified (d : Catalogue) (v : Options) (a : Lit) : Bool :=
  let paid := occupied v
  v[a.1.val].all fun q => q == a.2 || !plausible d v paid a.1 q

def withClaim (v : Options) (a : Lit) := v.set a.1.val [a.2]

def forcedChain (d : Catalogue) (v : Options) (targets : Row) : Nat → Bool
  | 0 => targets.isEmpty
  | n+1 =>
    match targets.find? (justified d v) with
    | none => targets.isEmpty
    | some a => forcedChain d (withClaim v a) (targets.erase a) n

variable {d : Catalogue} {v : Options} {b : Board}

theorem single_justified (ok : Physical d b) (inc : includes v b) {a : Lit}
    (h : justified d v a = true) : b a.1 = a.2 := by
  have test := List.all_eq_true.mp h (b a.1) (inc a.1)
  simpa [plausible_actual ok inc a.1] using test

theorem withClaim_safe (inc : includes v b) {a : Lit}
    (h : b a.1 = a.2) : includes (withClaim v a) b := by
  intro x
  simp only [withClaim,Vector.getElem_set]
  split
  · rename_i eq
    have same : a.1 = x := Fin.ext eq
    subst x
    exact List.mem_singleton.mpr h
  · exact inc x

theorem forced_sound (ok : Physical d b) (inc : includes v b)
    {targets : Row} {n : Nat} (h : forcedChain d v targets n = true) : Holds b targets := by
  induction n generalizing v targets with
  | zero =>
    have eq := List.isEmpty_iff.mp h
    simp [eq,Holds]
  | succ n ih =>
    simp only [forcedChain] at h
    split at h
    · simp [List.isEmpty_iff.mp h,Holds]
    · rename_i a found
      have accept := single_justified ok inc (List.find?_some found)
      intro elt mem
      by_cases same : elt = a
      · subst elt; exact accept
      · exact ih (withClaim_safe inc accept) h elt ((List.mem_erase_of_ne same).mpr mem)

#print axioms forced_sound
end Gold

namespace Gold

-- Keep every parent option at every seat still free. The assignments
-- supplied here must be the old ones, the attempted move, or consequences
-- justified by forced_sound. No child domain participates in this test.
def placedOptions (prior : Seat → List Pose) (known : PartialBoard) : Options :=
  Vector.ofFn fun x =>
    match known x with
    | none => prior x
    | some p => [p]

theorem placed_includes {prior : Seat → List Pose} {known : PartialBoard} {b : Board}
    (live : ∀ x, b x ∈ prior x) (agree : Restriction b known) :
    includes (placedOptions prior known) b := by
  intro x
  simp only [placedOptions,Vector.getElem_ofFn]
  split
  · exact live x
  · rename_i p h; exact List.mem_singleton.mpr (agree x p h)

theorem earlier_deletion {prior : Seat → List Pose} {known : PartialBoard} {b : Board}
    {d : Catalogue} (ok : Physical d b) (live : ∀ x, b x ∈ prior x) (agree : Restriction b known)
    {x : Seat} {p : Pose}
    (h : plausible d (placedOptions prior known) (occupied (placedOptions prior known)) x p = false) :
    b x ≠ p := by
  intro eq
  rw [← eq,plausible_actual ok (placed_includes live agree) x] at h
  contradiction

#print axioms earlier_deletion
end Gold
