import Gold.Partition

/- The runtime has three obligations on decoded tasks: the plan joins,
   each reported index names a successful cut, and the completed indices
   cover the batch exactly once. No queue ordering is assumed. -/
namespace Gold.Linked

def ordered (i j : Nat) : Bool := decide (i ≤ j)

def account (n : Nat) (ids : List Nat) : Bool :=
  decide (ids.mergeSort ordered = List.range n)

theorem account_iff (n : Nat) (ids : List Nat) :
    account n ids = true ↔ ids.Perm (List.range n) := by
  rw [account, decide_eq_true_eq]
  have h := List.mergeSort_perm ids ordered
  constructor
  · intro he
    rw [he] at h
    exact h.symm
  · intro p
    apply List.Perm.eq_of_pairwise (le := (· ≤ ·))
    · exact fun a b _ _ => Nat.le_antisymm
    · have ht : ∀ a b c, ordered a b → ordered b c → ordered a c := by
        simp only [ordered, decide_eq_true_eq]
        exact fun a b c => Nat.le_trans
      have hl : ∀ a b, (ordered a b || ordered b a) = true := by
        simp only [Bool.or_eq_true, ordered, decide_eq_true_eq]
        exact Nat.le_total
      simpa [ordered] using List.pairwise_mergeSort ht hl ids
    · exact List.pairwise_le_range
    · exact h.trans p

def endpoints (c : Cut) := (c.before, c.after)

-- Check the sequence of exits and pending paths without carrying any
-- additional copies of the claims between workers.
def joins : List (Cursor × Cursor) → Cursor → Bool
  | [], s => finish s
  | (first,last)::rest, s => decide (s = first) && joins rest last

theorem joins_eq (pieces : List Cut) (s : Cursor) :
    joins (pieces.map endpoints) s = wire pieces s := by
  induction pieces generalizing s with
  | nil => rfl
  | cons c cs ih => simp only [List.map_cons, endpoints, joins, wire, ih]

structure Job where
  root : Row
  exits : Group
  cuts : List Cut

def joined (j : Job) : Bool :=
  joins (j.cuts.map endpoints) (beginJob j.root j.exits)

variable {d : Catalogue}

def discharged (d : Catalogue) (c : Cut) : Prop :=
  ∃ a : StreamCheck.Reader d, confirmed a c = true

theorem every_cut {jobs : List Job} {ids : List Nat}
    (whole : account (jobs.flatMap Job.cuts).length ids = true)
    (passed : ∀ i ∈ ids, ∀ c, (jobs.flatMap Job.cuts)[i]? = some c → discharged d c)
    {j : Job} (hj : j ∈ jobs) : ∀ c ∈ j.cuts, discharged d c := by
  intro c hc
  have mem : c ∈ jobs.flatMap Job.cuts := List.mem_flatMap.mpr ⟨j,hj,hc⟩
  obtain ⟨i,hi⟩ := List.getElem?_of_mem mem
  have inside := (List.getElem?_eq_some_iff.mp hi).choose
  have found := ((account_iff _ _).mp whole).mem_iff.mpr (List.mem_range.mpr inside)
  exact passed i found c hi

theorem accounted (a : StreamCheck.Reader d) {jobs : List Job} {ids : List Nat}
    (whole : account (jobs.flatMap Job.cuts).length ids = true)
    (linked : ∀ j ∈ jobs, joined j = true)
    (passed : ∀ i ∈ ids, ∀ c, (jobs.flatMap Job.cuts)[i]? = some c → discharged d c)
    {j : Job} (hj : j ∈ jobs) :
    let cs := j.cuts.flatMap Cut.claims
    let s := beginJob j.root j.exits
    paths cs s = true ∧ cs.all (strict a) = true ∧
      StreamCheck.run a (tape cs s) s.todo s.exits = true := by
  have connected := linked j hj
  rw [joined, joins_eq] at connected
  exact scheduled a j.cuts j.cuts _ connected (List.Perm.refl _) (every_cut whole passed hj)

variable {b : Board} {gs : List Transport.Map} {layers : List Recovery.Layer}

theorem covered_batch (a : StreamCheck.Reader d) (answer : Line.Answer d b)
    (audit : Ground.audit d gs layers = true) {jobs : List Job} {ids : List Nat}
    (whole : account (jobs.flatMap Job.cuts).length ids = true)
    (linked : ∀ j ∈ jobs, joined j = true)
    (passed : ∀ i ∈ ids, ∀ c, (jobs.flatMap Job.cuts)[i]? = some c → discharged d c)
    {j : Job} (hj : j ∈ jobs) (base : Holds b j.root) : Covers b j.exits :=
  StreamCheck.checked_job a answer audit base (accounted a whole linked passed hj).2.2

#print axioms account_iff
#print axioms joins_eq
#print axioms every_cut
#print axioms accounted
#print axioms covered_batch
end Gold.Linked
