import Gold.Chain

/- The dynamic loop test follows a strand until it returns to the same
   directed endpoint. Relate this actual executable test to a global
   condition on the COMPLETE board. A partial board is never an input
   to the definition of a single tour. -/
namespace Gold.Tour

abbrev Point := Seat × Nat
def full (b : Board) : PartialBoard := fun x => some (b x)

def landing (d : Catalogue) (u : Point) (s : Nat) (q : Pose) : Point :=
  let y := neighbour u.1 s
  let h := side y q (toward y u.1).get! % 3
  (y,d.wiring[q/6]![11*h+10-u.2%11]!)

def hop (d : Catalogue) (look : PartialBoard) (u : Point) : Option Point :=
  match look u.1 with
  | none => none
  | some p =>
    match [0,1,2].find? (fun s => (side u.1 p s)%3 == u.2/11) with
    | none => none
    | some s =>
      match look (neighbour u.1 s) with
      | none => none
      | some q =>
        let v := landing d u s q
        if v.2 == 33 then none else some v

-- A directed endpoint encountered on a printed segment. From either
-- direction along a single loop, the walk visits every printed piece.
def Printed (d : Catalogue) (b : Board) (u : Point) : Prop :=
  u.2 ≠ 33 ∧ ∃ k < 33, d.wiring[b u.1 / 6]![k]! = u.2

def walk (d : Catalogue) (b : Board) (u : Point) : Nat → Option Point
  | 0 => some u
  | n+1 => (walk d b u n).bind (hop d (full b))

def ThroughAll (d : Catalogue) (b : Board) : Prop :=
  ∀ u, Printed d b u → ∀ x : Seat, ∃ n k, walk d b u n = some (x,k)

-- Positive length. A zero-step walk at the root is no contradiction.
inductive Back (d : Catalogue) (look : PartialBoard) (r : Point) : Point → Prop where
  | last {u} : hop d look u = some r → Back d look r u
  | more {u v} : hop d look u = some v → Back d look r v → Back d look r u

variable {d : Catalogue} {b : Board} {look : PartialBoard} {u v r : Point}

theorem agrees (sub : Restriction b look) (step : hop d look u = some v) :
    look u.1 ≠ none ∧ hop d (full b) u = some v ∧ Printed d b v := by
  simp only [hop] at step
  split at step
  · cases step
  rename_i p hp
  split at step
  · cases step
  rename_i s hs
  split at step
  · cases step
  rename_i q hq
  split at step
  · cases step
  rename_i live
  have eq := Option.some.inj step
  subst v
  refine ⟨by simp [hp],?_,?_⟩
  · simp only [hop,full,sub _ _ hp,hs,sub _ _ hq]
    exact ite_eq_right live
  · refine ⟨by simpa using live,?_⟩
    let h := side (neighbour u.1 s) q (toward (neighbour u.1 s) u.1).get! % 3
    have sm : h < 3 := Nat.mod_lt _ (by decide)
    refine ⟨11*h+10-u.2%11,by omega,?_⟩
    simp only [landing,sub _ _ hq,h]

theorem on_path (sub : Restriction b look) (circle : Back d look r r)
    (seen : Back d look r u) :
    look u.1 ≠ none ∧ ∃ v, hop d (full b) u = some v ∧ Back d look r v := by
  cases seen with
  | last step =>
    have h := agrees sub step
    exact ⟨h.1,r,h.2.1,circle⟩
  | more step tail =>
    have h := agrees sub step
    exact ⟨h.1,_,h.2.1,tail⟩

theorem printed_return (sub : Restriction b look) (route : Back d look r u) :
    Printed d b r := by
  induction route with
  | last step => exact (agrees sub step).2.2
  | more _ _ ih => exact ih

theorem stays (sub : Restriction b look) (circle : Back d look r r)
    {n : Nat} (path : walk d b r n = some u) : Back d look r u := by
  induction n generalizing u with
  | zero =>
    have eq : r = u := Option.some.inj path
    exact eq ▸ circle
  | succ n ih =>
    simp only [walk] at path
    cases prev : walk d b r n with
    | none => simp [prev] at path
    | some v =>
      obtain ⟨w,h,keep⟩ := (on_path sub circle (ih prev)).2
      have eq : w = u := by simpa [prev,h] using path
      exact eq ▸ keep

theorem cannot_return (all : ThroughAll d b) (sub : Restriction b look)
    (missing : ∃ x, look x = none) : ¬ Back d look r r := by
  intro circle
  obtain ⟨x,gone⟩ := missing
  obtain ⟨n,k,path⟩ := all r (printed_return sub circle) x
  exact (on_path sub circle (stays sub circle path)).1 gone

-- Name the exact loop body produced by the original imperative definition.
-- The equality below is definitional, so changes to closedAt require
-- rechecking the correspondence, including the failure exits.
abbrev Cursor := Option Bool × Point

def tick (d : Catalogue) (look : PartialBoard) (r : Point) (_ : Nat) (pos : Cursor) :
    Id (ForInStep Cursor) :=
  let u := pos.2
  match look u.1 with
  | some p =>
    match [0,1,2].find? (fun j => side u.1 p j % 3 == u.2/11) with
    | some s =>
      match look (neighbour u.1 s) with
      | some q =>
        let v := landing d u s q
        if v.2 == 33 then .done (some false,u.1,v.2)
        else if v.1 == r.1 && v.2 == r.2 then .done (some true,u.1,v.2)
        else .yield (none,v)
      | _ => .done (some false,u)
    | _ => .done (some false,u)
  | _ => .done (some false,u)

theorem exact_body (d : Catalogue) (look : PartialBoard) (limit : Nat) (x : Seat) (k : Nat) :
    closedAt d look limit x k =
      (forIn [:limit] (none,x,k) (tick d look (x,k))).1.getD false := by
  rfl

def TickOK (d : Catalogue) (look : PartialBoard) (r u : Point) : ForInStep Cursor → Prop
  | .done out => out.1 = some true → hop d look u = some r
  | .yield out => out.1 = none ∧ hop d look u = some out.2

theorem tick_ok (d : Catalogue) (look : PartialBoard) (r u : Point) (i : Nat) :
    TickOK d look r u (tick d look r i (none,u)) := by
  simp only [tick]
  split
  case h_2 => simp [TickOK]
  rename_i p hp
  split
  case h_2 => simp [TickOK]
  rename_i s hs
  split
  case h_2 => simp [TickOK]
  rename_i q hq
  split
  · simp [TickOK]
  rename_i hit
  split
  · rename_i agree
    have eq : landing d u s q = r := by
      simp only [Bool.and_eq_true,beq_iff_eq] at agree
      exact Prod.ext agree.1 agree.2
    simp only [TickOK,hop,hp,hs,hq,ite_eq_right hit]
    exact fun _ => congrArg some eq
  · simp only [TickOK,hop,hp,hs,hq,ite_eq_right hit,and_self]

theorem ran_back (d : Catalogue) (look : PartialBoard) (r u : Point) (is : List Nat)
    (found : (forIn is (none,u) (tick d look r)).1.getD false = true) : Back d look r u := by
  induction is generalizing u with
  | nil => cases found
  | cons i is ih =>
    rw [List.forIn_cons] at found
    have good := tick_ok d look r u i
    cases eq : tick d look r i (none,u) with
    | done out =>
      rw [eq] at good found
      change out.1.getD false = true at found
      apply Back.last
      apply good
      cases h : out.1 <;> simp [h] at found ⊢
      exact found
    | yield out =>
      rw [eq] at good found
      simp only [TickOK] at good
      obtain ⟨o,v⟩ := out
      obtain ⟨rfl,step⟩ : o = none ∧ hop d look u = some v := good
      exact Back.more step (ih v found)

theorem no_short (all : ThroughAll d b) (sub : Restriction b look)
    (missing : ∃ x, look x = none) (limit : Nat) (x : Seat) (k : Nat) :
    closedAt d look limit x k = false := by
  rw [exact_body,Std.Legacy.Range.forIn_eq_forIn_range']
  exact Bool.eq_false_iff.mpr fun h => cannot_return all sub missing (ran_back d look _ _ _ h)

#print axioms no_short

end Gold.Tour
