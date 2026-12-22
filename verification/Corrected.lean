import Gold.Line
import solution.Gold

/- Apply exactly the definition of a solution used by Gold.Campaign.no_answer
   to the corrected catalogue. Only the wiring field occurs in Line.Answer.
   There are no search tables, certificates of pruning or symmetry hypotheses. -/
namespace Corrected
open Gold Gold.Line Gold.Tour

def board (x : Seat) : Pose :=
  let p := Gold.placement[x.val]!
  6*p.1 + p.2

def pairing (r : Array Nat) (k : Nat) : Nat :=
  if r[k]! = 0 then 33 else (List.range 33).findIdx (fun j => j != k && r[j]! == r[k]!)

def catalogue : Catalogue where
  mates := #[]
  stars := #[]
  fans := #[]
  wiring := Gold.digitRows.map (fun r => ((List.range 33).map (pairing r)).toArray)

def point (id : Nat) : Point :=
  let t := id / 6
  (Fin.ofNat 160 Gold.labelCells[t]!, Gold.endpointSlots[t]![id%6]!)

def validSeat (x : Seat) : Bool :=
  board x < 960 && board x % 2 == hand x && Gold.labelCells[tile (board x)]! == x.val

def slots (x : Seat) (i : Nat) : Bool :=
  let y := neighbour x i
  let j := (toward y x).getD 3
  (List.range 11).all fun k =>
    mark catalogue (side x (board x) i) k == mark catalogue (side y (board y) j) (10-k)

def address (x : Seat) (k : Nat) : Bool :=
  let t := tile (board x)
  let r := Gold.endpointSlots[t]!
  let i := r.toList.idxOf k
  wire catalogue board (x,k) == 33 || (t < 160 && i < r.size && point (6*t+i) == (x,k))

def ids := Gold.baseLoops.flatMap fun row =>
  row.flatMap fun p => [p, Gold.globalMate Gold.inside p]

def route := ids.map point

def crosses (u v : Point) : Bool :=
  match toward u.1 v.1, toward v.1 u.1 with
  | some i, some j =>
      side u.1 (board u.1) i%3 == u.2/11 && side v.1 (board v.1) j%3 == v.2/11 &&
      u.2%11 + v.2%11 == 10
  | _, _ => false

def step (u v : Point) : Bool :=
  (other catalogue board u == v && other catalogue board v == u) || crosses u v

def lit (u : Point) : Bool := u.2 < 33 && wire catalogue board u != 33

def walk : List Point → Bool
  | [] => true
  | [p] => lit p
  | p::q::rest => lit p && step p q && walk (q::rest)

set_option maxHeartbeats 0
set_option maxRecDepth 10000

-- These four finite checks use kernel reduction on the supplied data.
theorem seats : (List.finRange 160).all validSeat = true := by decide +kernel
theorem fits : (List.finRange 160).all (fun x => [0,1,2].all (slots x)) = true := by
  decide +kernel
theorem locations : (List.finRange 160).all (fun x => (List.range 33).all (address x)) = true := by
  decide +kernel
theorem walked : walk route = true := by decide +kernel

-- Turn the checks into the five propositions in Line.Answer.
theorem atSeat (x : Seat) : board x < 960 ∧ board x % 2 = hand x ∧
    Gold.labelCells[tile (board x)]! = x.val := by
  have h := List.all_eq_true.mp seats x (List.mem_finRange x)
  simpa only [validSeat, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, and_assoc] using h

theorem matching : Matches catalogue board := by
  intro x y i j hi hj k hk
  have m : i ∈ [0,1,2] := List.mem_of_find?_eq_some hi
  have e : neighbour x i = y := by
    have s := List.find?_some (p := fun s => neighbour x s == y) (l := [0,1,2]) hi
    exact beq_iff_eq.mp s
  have a := List.all_eq_true.mp (List.all_eq_true.mp fits x (List.mem_finRange x)) i m
  simp only [slots, e, hj, Option.getD_some] at a
  exact beq_iff_eq.mp (List.all_eq_true.mp a k (List.mem_range.mpr hk))

theorem index_mem (t i : Nat) (ht : t < 160) (hi : i < Gold.endpointSlots[t]!.size) :
    6*t+i ∈ Gold.endpointIds := by
  unfold Gold.endpointIds
  exact List.mem_flatMap.mpr ⟨t, List.mem_range.mpr ht,
    List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩⟩

-- Gold.oneLoop proves this order uses both ends of every segment.
theorem ordered : ids.Perm Gold.endpointIds := by
  have h := Gold.oneLoop.1
  unfold Gold.cycleCertificate at h
  exact List.isPerm_iff.mp ((Bool.and_eq_true _ _).mp h).1

theorem located (t i : Nat) (ht : t < 160) (hi : i < Gold.endpointSlots[t]!.size) :
    point (6*t+i) ∈ route := by
  exact List.mem_map_of_mem (f := point) (ordered.mem_iff.mpr (index_mem t i ht hi))

theorem covers (u : Point) (ink : Ink catalogue board u) : u ∈ route := by
  obtain ⟨x, k⟩ := u
  have h := List.all_eq_true.mp (List.all_eq_true.mp locations x (List.mem_finRange x))
    k (List.mem_range.mpr ink.1)
  simp only [address, Bool.or_eq_true] at h
  have z := h
  have h1 := z.resolve_left (fun e => ink.2 (beq_iff_eq.mp e))
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h1
  obtain ⟨⟨ht, hi⟩, he⟩ := h1
  exact he ▸ located _ _ ht hi

abbrev Reach := Path catalogue board

theorem join {x y z : Point} (a : Reach x y) (b : Reach y z) : Reach x z := by
  induction b with
  | here => exact a
  | printed _ ih => exact .printed ih
  | seam _ h i ih => exact .seam ih h i

theorem inkAt {p : Point} (h : lit p = true) : Ink catalogue board p := by
  simpa only [lit, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, Ink] using h

theorem crossing {p q : Point} (h : crosses p q = true) : Across board p q := by
  unfold crosses at h
  split at h
  · next i j hi hj =>
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    exact ⟨i, j, hi, hj, h.1.1, h.1.2, h.2⟩
  · contradiction

theorem adjacent {p q : Point} (hp : Ink catalogue board p) (hq : Ink catalogue board q)
    (h : step p q = true) : Reach p q ∧ Reach q p := by
  rcases (Bool.or_eq_true _ _).mp h with e | e
  · simp only [Bool.and_eq_true, beq_iff_eq] at e
    exact ⟨e.1 ▸ Path.printed (.here hp), e.2 ▸ Path.printed (.here hq)⟩
  · exact ⟨.seam (.here hp) (crossing e) hq, .seam (.here hq) (crossing e).reverse hp⟩

theorem reaches {p : Point} {xs : List Point} (h : walk (p::xs) = true) :
    Ink catalogue board p ∧ ∀ q ∈ p::xs, Reach p q ∧ Reach q p := by
  induction xs generalizing p with
  | nil =>
    have hp := inkAt (p := p) h
    refine ⟨hp, fun q hq => ?_⟩
    have := List.mem_singleton.mp hq
    subst q
    exact ⟨.here hp, .here hp⟩
  | cons r rest ih =>
    rw [walk, Bool.and_eq_true, Bool.and_eq_true] at h
    have hp := inkAt h.1.1
    obtain ⟨hr, tail⟩ := ih h.2
    obtain ⟨pr, rp⟩ := adjacent hp hr h.1.2
    refine ⟨hp, fun q hq => ?_⟩
    rcases List.mem_cons.mp hq with rfl | m
    · exact ⟨.here hp, .here hp⟩
    · exact ⟨join pr (tail q m).1, join (tail q m).2 rp⟩

theorem connected (u v : Point) (hu : Ink catalogue board u) (hv : Ink catalogue board v) :
    Reach u v := by
  have a := covers u hu
  have b := covers v hv
  have h := walked
  cases e : route with
  | nil =>
    rw [e] at a
    contradiction
  | cons p xs =>
    rw [e] at a b h
    exact join ((reaches h).2 u a).2 ((reaches h).2 v b).1

theorem solved : Gold.Line.Answer catalogue board where
  unique x y h := Fin.ext (by rw [← (atSeat x).2.2, ← (atSeat y).2.2, h])
  handed x := (atSeat x).2.1
  bound x := (atSeat x).1
  matchesSlots := matching
  connected := connected

#print axioms solved
end Corrected
