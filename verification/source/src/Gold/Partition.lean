import Gold.Linked

/- Even if the planner is wrong, its proposed boundaries are not premises of
   the mathematical result. Check every proposed transition and require the
   transitions to join, in input order, from the given root to exact exhaustion. -/
namespace Gold.Linked

structure Cut where
  before : Cursor
  claims : List Claim
  after : Cursor

def wire : List Cut → Cursor → Bool
  | [], s => finish s
  | c::cs, s => decide (s = c.before) && wire cs c.after

variable {d : Catalogue}

def confirmed (a : StreamCheck.Reader d) (c : Cut) : Bool :=
  decide (walk a c.claims c.before = some c.after)

-- A pool may construct many separate indices from the same catalogue.
theorem walk_eq (a b : StreamCheck.Reader d) (cs : List Claim) (s : Cursor) :
    walk a cs s = walk b cs s := by
  induction cs generalizing s with
  | nil => rfl
  | cons c cs ih =>
    have same : step a s c = step b s c := by
      simp only [step, StreamCheck.accept_eq]
    rw [walk, walk, same, funext ih]

theorem arbitrary_cuts (a : StreamCheck.Reader d) (pieces : List Cut) (s : Cursor)
    (join : wire pieces s = true) (checked : ∀ c ∈ pieces, confirmed a c = true) :
    pass a s (pieces.flatMap Cut.claims) = true := by
  induction pieces generalizing s with
  | nil => exact join
  | cons c cs ih =>
    obtain ⟨start,tail⟩ := (Bool.and_eq_true _ _).mp join
    have finished := of_decide_eq_true (show decide (walk a c.claims c.before = some c.after) = true
      from checked c (List.mem_cons_self ..))
    have rest := ih c.after tail (fun y h => checked y (List.mem_cons_of_mem _ h))
    rw [of_decide_eq_true start, List.flatMap_cons, pass, walk_append, finished]
    exact rest

-- Identical endpoints and an exact permutation of tasks suffice. No order
-- among workers, correctness of an unchecked prediction, or axiom about a
-- successful solver run is needed.
theorem scheduled (a : StreamCheck.Reader d) (pieces done : List Cut) (s : Cursor)
    (join : wire pieces s = true) (order : done.Perm pieces)
    (checked : ∀ c ∈ done, ∃ i : StreamCheck.Reader d, confirmed i c = true) :
    let cs := pieces.flatMap Cut.claims
    paths cs s = true ∧ cs.all (strict a) = true ∧
      StreamCheck.run a (tape cs s) s.todo s.exits = true := by
  have all : ∀ c ∈ pieces, confirmed a c = true := by
    intro c hc
    obtain ⟨i,yes⟩ := checked c (order.mem_iff.mpr hc)
    unfold confirmed at *
    rw [walk_eq a i]
    exact yes
  have ok := arbitrary_cuts a pieces s join all
  rw [pass_eq, Bool.and_eq_true, Bool.and_eq_true] at ok
  exact ⟨ok.1.1, ok.1.2, ok.2⟩

variable {b : Board} {gs : List Transport.Map} {layers : List Recovery.Layer}

theorem scheduled_job (a : StreamCheck.Reader d) (answer : Line.Answer d b)
    (audit : Ground.audit d gs layers = true) {root : Row} {xs : Group}
    (pieces done : List Cut) (join : wire pieces (beginJob root xs) = true)
    (order : done.Perm pieces)
    (checked : ∀ c ∈ done, ∃ i : StreamCheck.Reader d, confirmed i c = true)
    (base : Holds b root) : Covers b xs :=
  StreamCheck.checked_job a answer audit base (scheduled a pieces done _ join order checked).2.2

#print axioms walk_eq
#print axioms arbitrary_cuts
#print axioms scheduled
#print axioms scheduled_job
end Gold.Linked
