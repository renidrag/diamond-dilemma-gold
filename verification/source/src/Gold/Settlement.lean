import Gold.Accounting

/- Join an arbitrary collection of certified jobs. The two sides of the
   multiset equality must match as paths, including their multiplicities.
   Each transfer must also strictly increase the number of placements. -/
namespace Gold.Linked

abbrev Ticket := Row × Group

-- Equality below compares the original paths. Ordering only groups
-- matching paths together, so soundness does not rely on a hash.
def rowLE : Row → Row → Bool
  | [],_ => true
  | _::_,[] => false
  | (x,p)::xs,(y,q)::ys =>
    if x.val != y.val then x.val < y.val
    else if p != q then p < q else rowLE xs ys

def increasing (t : Ticket) : Bool :=
  t.2.all fun x => decide (t.1.length < x.length ∧ x.length ≤ 160)

def balanced (starts ends_ : Group) (ts : List Ticket) : Bool :=
  ts.all increasing &&
  decide ((starts ++ ts.flatMap Prod.snd).mergeSort rowLE =
          (ts.map Prod.fst ++ ends_).mergeSort rowLE)

theorem matched {starts ends_ : Group} {ts : List Ticket}
    (h : balanced starts ends_ ts = true) :
    (starts ++ ts.flatMap Prod.snd).Perm (ts.map Prod.fst ++ ends_) := by
  have e := of_decide_eq_true ((Bool.and_eq_true _ _).mp h).2
  have p := List.mergeSort_perm (starts ++ ts.flatMap Prod.snd) rowLE
  rw [e] at p
  exact p.symm.trans (List.mergeSort_perm _ rowLE)

theorem transfer {b : Board} {starts ends_ : Group} {ts : List Ticket}
    (h : balanced starts ends_ ts = true)
    (valid : ∀ t ∈ ts, Holds b t.1 → Covers b t.2) :
    Covers b starts → Covers b ends_ := by
  have grow := ((Bool.and_eq_true _ _).mp h).1
  have link := matched h
  have follow : ∀ fuel : Nat, ∀ r ∈ starts ++ ts.flatMap Prod.snd,
      Holds b r → 160 < r.length + fuel → Covers b ends_ := by
    intro fuel
    induction fuel with
    | zero =>
      intro r hr ok depth
      rcases List.mem_append.mp (link.mem_iff.mp hr) with head|tail
      · obtain ⟨t,ht,rfl⟩ := List.mem_map.mp head
        obtain ⟨x,hx,_⟩ := valid t ht ok
        have inc : increasing t = true := List.all_eq_true.mp grow t ht
        have bounds : t.1.length < x.length ∧ x.length ≤ 160 :=
          of_decide_eq_true (List.all_eq_true.mp inc x hx)
        omega
      · exact ⟨r,tail,ok⟩
    | succ fuel ih =>
      intro r hr ok depth
      rcases List.mem_append.mp (link.mem_iff.mp hr) with head|tail
      · obtain ⟨t,ht,rfl⟩ := List.mem_map.mp head
        obtain ⟨x,hx,hb⟩ := valid t ht ok
        have inc : increasing t = true := List.all_eq_true.mp grow t ht
        have bounds : t.1.length < x.length ∧ x.length ≤ 160 :=
          of_decide_eq_true (List.all_eq_true.mp inc x hx)
        apply ih x (List.mem_append.mpr (.inr (List.mem_flatMap.mpr ⟨t,ht,hx⟩))) hb
        omega
      · exact ⟨r,tail,ok⟩
  rintro ⟨r,hr,hb⟩
  exact follow 161 r (List.mem_append.mpr (.inl hr)) hb (by omega)

def ticket (j : Job) : Ticket := (j.root,j.exits)

variable {d : Catalogue} {b : Board} {gs : List Transport.Map} {layers : List Recovery.Layer}

theorem checked_transfer (a : StreamCheck.Reader d) (answer : Line.Answer d b)
    (audit : Ground.audit d gs layers = true) {jobs : List Job} {ids : List Nat}
    (whole : account (jobs.flatMap Job.cuts).length ids = true)
    (linked : ∀ j ∈ jobs, joined j = true)
    (passed : ∀ i ∈ ids, ∀ c, (jobs.flatMap Job.cuts)[i]? = some c → discharged d c)
    {starts ends_ : Group} (ledger : balanced starts ends_ (jobs.map ticket) = true) :
    Covers b starts → Covers b ends_ := by
  apply transfer ledger
  intro t ht
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp ht
  exact covered_batch a answer audit whole linked passed hj

theorem closed_ledger (a : StreamCheck.Reader d) (answer : Line.Answer d b)
    (audit : Ground.audit d gs layers = true) {jobs : List Job} {ids : List Nat}
    (whole : account (jobs.flatMap Job.cuts).length ids = true)
    (linked : ∀ j ∈ jobs, joined j = true)
    (passed : ∀ i ∈ ids, ∀ c, (jobs.flatMap Job.cuts)[i]? = some c → discharged d c)
    {root : Row} (ledger : balanced [root] [] (jobs.map ticket) = true) :
    ¬ Holds b root := by
  intro h
  obtain ⟨_,none,_⟩ := checked_transfer a answer audit whole linked passed ledger
    ⟨root,List.mem_singleton_self _,h⟩
  exact List.not_mem_nil none

#print axioms matched
#print axioms transfer
#print axioms checked_transfer
#print axioms closed_ledger
end Gold.Linked
