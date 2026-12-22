import Gold.Entrance
import Gold.ReplyPair

/- The projections after inventory are sequential. Every pass receives
   exactly the output of the preceding pass. Contacts for each group
   of second centres must come from the SAME first group, even though
   the intervening menus may have shrunk. -/
namespace Gold.Chain
open Projection

abbrev Centre := Seat × Nat

structure Wave where
  first : Centre
  seconds : List Centre

def adjacentSeats (x : Seat) := [0,1,2].map (neighbour x)
def positions (x : Seat) := x :: adjacentSeats x

-- Deterministic native order, independently reconstructed from assignments.
-- Safety below holds even for a different schedule, including repetitions.
def schedule (parent : Array (Option Pose)) (m : Snapshot) : List Wave :=
  allSeats.filterMap fun x => do
    guard (fixed m x).isNone
    guard ((adjacentSeats x).any fun y => (fixed m y).isSome && parent[y.val]!.isNone)
    let t ← [0,1,2].find? fun j => (fixed m (neighbour x j)).isSome
    let targets := (adjacentSeats x).filter fun y => (fixed m y).isNone
    return ⟨(x,t),targets.map fun y => (y,(toward y x).getD 3)⟩

def contacts (x y : Seat) (g : Group) : List Nat :=
  (g.filterMap fun r => do
    let p ← claimed r x
    let q ← claimed r y
    return p*960+q).eraseDups.mergeSort

structure Event where
  layer : Nat
  centre : Centre
  rows : Nat
  changed : Nat
  domains : List (Seat × List Pose)
  pairs : List (Seat × List Nat)

structure Report where
  result : Option Options
  events : List Event

def stop (layer : Nat) (c : Centre) : Report :=
  ⟨none,[⟨layer,c,0,0,[],[]⟩]⟩

def emit (layer : Nat) (c : Centre) (g : Group) (before after : Options)
    (seconds : List Centre) (rest : Report) : Report :=
  let xs := positions c.1
  let losses := (xs.map fun y => before[y.val].length - after[y.val].length).sum
  let domains := xs.map fun y => (y,after[y.val])
  let pairs := seconds.map fun y => (y.1,contacts c.1 y.1 g)
  ⟨rest.result, ⟨layer,c,g.length,losses,domains,pairs⟩ :: rest.events⟩

def seconds (d : Catalogue) (g : Group) (v : Options) : List Centre → Report
  | [] => ⟨some v,[]⟩
  | c::cs =>
    let more := gather d v (carry g) c.1 c.2
    if more.isEmpty then stop 2 c else
    let next := reduceAt v more (positions c.1)
    emit 2 c more v next [] (seconds d g next cs)

def followWaves (d : Catalogue) (v : Options) : List Wave → Report
  | [] => ⟨some v,[]⟩
  | w::ws =>
    let c := w.first
    let g := gather d v freely c.1 c.2
    if g.isEmpty then stop 1 c else
    let next := reduceAt v g (positions c.1)
    let wave := emit 1 c g v next w.seconds (seconds d g next w.seconds)
    match wave.result with
    | none => wave
    | some last =>
      let tail := followWaves d last ws
      ⟨tail.result,wave.events ++ tail.events⟩

def Preserved (b : Board) (result : Option Options) : Prop :=
  ∃ v, result = some v ∧ includes v b

variable {d : Catalogue} {b : Board} {v : Options} {g : Group}

theorem nonempty (cov : Covers b g) : g.isEmpty = false := by
  obtain ⟨_,mem,_⟩ := cov
  cases g <;> simp_all

theorem seconds_safe (ok : Physical d b) (inc : includes v b) (cov : Covers b g)
    (cs : List Centre) : Preserved b (seconds d g v cs).result := by
  induction cs generalizing v with
  | nil => exact ⟨v,rfl,inc⟩
  | cons c cs ih =>
    have more := next_safe ok inc cov c.1 c.2
    simp only [seconds,nonempty more,Bool.false_eq_true,ite_false,emit]
    exact ih (reduceAt_safe inc more _)

theorem waves_safe (ok : Physical d b) (inc : includes v b) (ws : List Wave) :
    Preserved b (followWaves d v ws).result := by
  induction ws generalizing v with
  | nil => exact ⟨v,rfl,inc⟩
  | cons w ws ih =>
    have cov := first_safe ok inc w.first.1 w.first.2
    have next := reduceAt_safe inc cov (positions w.first.1)
    obtain ⟨last,eq,live⟩ := seconds_safe ok next cov w.seconds
    simp only [followWaves,nonempty cov,Bool.false_eq_true,ite_false,emit,eq]
    exact ih live

#print axioms waves_safe

end Gold.Chain
