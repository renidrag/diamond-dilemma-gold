import Gold.Settlement

/- Batches are verified independently. Keep the exact input and exit
   paths for each job, in the same order as the job check. The final
   multiset comparison can run after releasing the individual claims.
   Identifiers are local to a batch, and are checked separately in each. -/
namespace Gold.Linked

structure Batch where
  jobs : List Job
  ids : List Nat

def evidence (d : Catalogue) (w : Batch) : Prop :=
  account (w.jobs.flatMap Job.cuts).length w.ids = true ∧
  (∀ j ∈ w.jobs, joined j = true) ∧
  (∀ i ∈ w.ids, ∀ c, (w.jobs.flatMap Job.cuts)[i]? = some c → discharged d c)

def boundaries (w : Batch) : List Ticket := w.jobs.map ticket

variable {d : Catalogue} {b : Board} {gs : List Transport.Map} {layers : List Recovery.Layer}

theorem transfer_batches (a : StreamCheck.Reader d) (answer : Line.Answer d b)
    (audit : Ground.audit d gs layers = true) {ws : List Batch}
    (accepted : ∀ w ∈ ws, evidence d w)
    {starts ends_ : Group} (ledger : balanced starts ends_ (ws.flatMap boundaries) = true) :
    Covers b starts → Covers b ends_ := by
  apply transfer ledger
  intro t ht
  obtain ⟨w,hw,ht⟩ := List.mem_flatMap.mp ht
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp ht
  obtain ⟨whole,linked,passed⟩ := accepted w hw
  exact covered_batch a answer audit whole linked passed hj

theorem closed_batches (a : StreamCheck.Reader d) (answer : Line.Answer d b)
    (audit : Ground.audit d gs layers = true) {ws : List Batch}
    (accepted : ∀ w ∈ ws, evidence d w)
    {starts : Group} (ledger : balanced starts [] (ws.flatMap boundaries) = true) :
    ¬ Covers b starts := by
  intro h
  obtain ⟨_,empty,_⟩ := transfer_batches a answer audit accepted ledger h
  exact List.not_mem_nil empty

#print axioms transfer_batches
#print axioms closed_batches

end Gold.Linked
