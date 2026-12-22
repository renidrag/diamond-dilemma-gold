import Gold.Carry

/- At each cell there must be ONE ticket admitting every true row,
   since a completion has a single pose at that cell. Different pairs of
   rows can have different witnesses even when no such ticket exists.
   A claim below is a set of row indices containing every live index
   of some covered group. Its indices are local to this one call. -/
namespace Gold.Triple

abbrev Claims := List (List Nat)

def exhibits (gs : Blocks) (live : Nat) (qs : Claims) : Prop :=
  ∀ q ∈ qs, ∃ g ∈ gs, ∀ t ∈ g, live.testBit t.1 = true → t.1 ∈ q

def accepts (qs : Claims) (mask : Nat) :=
  qs.all fun q => q.any fun i => mask.testBit i

def possible (qs : Claims) (us vs : Offers) (p : Pose) :=
  us.any fun u => u.pose == p && vs.any fun v => accepts qs (u.bits &&& v.bits)

variable {b : Board} {gs : Blocks} {x y : Seat} {live : Nat}
    {qs : Claims} {us vs : Offers}

theorem accepts_actual (covers : AllCovered b (bodies gs)) (alive : Complete b gs live)
    (shown : exhibits gs live qs) {bits : Nat} (trueBits : Complete b gs bits) :
    accepts qs bits = true := by
  apply List.all_eq_true.mpr
  intro q hq
  obtain ⟨g,hg,included⟩ := shown q hq
  obtain ⟨i,r,m,h⟩ := choose_true covers hg
  have hi : TrueAt b gs i := ⟨r,List.mem_flatten.mpr ⟨g,hg,m⟩,h⟩
  exact List.any_eq_true.mpr ⟨i,included (i,r) m (alive i hi),trueBits i hi⟩

theorem possible_actual (covers : AllCovered b (bodies gs)) (alive : Complete b gs live)
    (shown : exhibits gs live qs) (src : GoodAt b gs x us) (dst : GoodAt b gs y vs) :
    possible qs us vs (b x) = true := by
  obtain ⟨u,mu,pose,hu⟩ := src
  obtain ⟨v,mv,_,hv⟩ := dst
  exact List.any_eq_true.mpr ⟨u,mu,Bool.and_eq_true_iff.mpr
    ⟨beq_iff_eq.mpr pose,List.any_eq_true.mpr
      ⟨v,mv,accepts_actual covers alive shown (Carry.both hu hv)⟩⟩⟩

/- A single choice of row indices works across every ticket of the
   real solution. This is stronger than asking each pair of seats
   separately. No bound on the size of the product is assumed. -/
def admits (ts : Offers) (ids : List Nat) :=
  ts.any fun t => ids.all fun i => t.bits.testBit i

inductive Picks : List Nat → Claims → Prop where
  | nil : Picks [] []
  | cons {i : Nat} {q : List Nat} {ids : List Nat} {rest : Claims} :
      i ∈ q → Picks ids rest → Picks (i::ids) (q::rest)

theorem select_rows (covers : AllCovered b (bodies gs)) (alive : Complete b gs live)
    (shown : exhibits gs live qs) :
    ∃ ids : List Nat, Picks ids qs ∧
      ∀ i ∈ ids, TrueAt b gs i := by
  induction qs with
  | nil => exact ⟨[],.nil,by simp⟩
  | cons q qs ih =>
    obtain ⟨g,hg,included⟩ := shown q (by simp)
    obtain ⟨i,r,m,h⟩ := choose_true covers hg
    have hi : TrueAt b gs i := ⟨r,List.mem_flatten.mpr ⟨g,hg,m⟩,h⟩
    obtain ⟨ids,picked,ok⟩ := ih fun p hp => shown p (List.mem_cons_of_mem _ hp)
    refine ⟨i::ids, .cons (included (i,r) m (alive i hi)) picked, ?_⟩
    intro j hj
    rcases List.mem_cons.mp hj with h | h
    · exact h.symm ▸ hi
    · exact ok j h

theorem one_tuple (covers : AllCovered b (bodies gs)) (alive : Complete b gs live)
    (shown : exhibits gs live qs) {es : Carry.Entries} (good : Carry.genuine b gs es) :
    ∃ ids : List Nat, Picks ids qs ∧
      ∀ e ∈ es, admits e.2 ids = true := by
  obtain ⟨ids,picked,ok⟩ := select_rows covers alive shown
  refine ⟨ids,picked,?_⟩
  intro e m
  obtain ⟨t,ht,_,truth⟩ := good e m
  exact List.any_eq_true.mpr ⟨t,ht,List.all_eq_true.mpr fun i hi => truth i (ok i hi)⟩

/- Checked against the archived trace by triple.py. The numerical facts
   below require no solver assumptions. Interpreting them as a board
   exclusion requires the stated coverage and ticket hypotheses. -/
def groups : Claims := [[15,17,18],[37,38],[52,53]]
def mask : Nat := 986850640203781848
def cell28 : Offers := [⟨96,986850463923081344⟩,⟨320,986850463940084440⟩,⟨354,982346864295936728⟩,⟨680,626187559396050112⟩,⟨740,986850345108112088⟩,⟨894,977843264668566168⟩]
def cell153 : Offers := [⟨49,982346864312882896⟩,⟨513,986850463923081344⟩,⟨527,982347040526042824⟩,⟨941,986850345108112024⟩]

theorem pairs_pass :
    possible [[15,17,18],[37,38]] cell28 cell153 894 = true ∧
    possible [[15,17,18],[52,53]] cell28 cell153 894 = true ∧
    possible [[37,38],[52,53]] cell28 cell153 894 = true := by decide +kernel

theorem triple_fails : possible groups cell28 cell153 894 = false := by decide +kernel

theorem excludes_894 (covers : AllCovered b (bodies gs)) (alive : Complete b gs mask)
    (shown : exhibits gs mask groups) (src : GoodAt b gs 28 cell28)
    (dst : GoodAt b gs 153 cell153) : b 28 ≠ 894 := by
  intro eq
  have h := possible_actual covers alive shown src dst
  rw [eq,triple_fails] at h
  contradiction

/- To connect the numerical example to a recorded stock derivation
   it is enough to exhibit a whole group behind each of its claims
   and show that the recorded tables contain every reconstructed
   ticket. Deliberately allow extra offers on the example side. -/
def coversClaims (gs : Blocks) : Bool :=
  groups.all fun q => gs.any fun g =>
    g.all fun t => !(mask.testBit t.1) || decide (t.1 ∈ q)

theorem covered_claims (yes : coversClaims gs = true) : exhibits gs mask groups := by
  intro q hq
  obtain ⟨g,hg,all⟩ := List.any_eq_true.mp (List.all_eq_true.mp yes q hq)
  refine ⟨g,hg,?_⟩
  intro t ht live
  have either := List.all_eq_true.mp all t ht
  simpa [live] using either

def contains (src shown : Offers) : Bool :=
  src.all fun u => shown.any fun t => t.pose == u.pose && t.bits == (u.bits &&& mask)

theorem contains_good (alive : Complete b gs mask) (src : GoodAt b gs x us)
    (inclusion : contains us vs = true) : GoodAt b gs x vs := by
  obtain ⟨u,m,pose,bits⟩ := src
  obtain ⟨t,n,h⟩ := List.any_eq_true.mp (List.all_eq_true.mp inclusion u m)
  obtain ⟨a,c⟩ := Bool.and_eq_true_iff.mp h
  exact ⟨t,n,(beq_iff_eq.mp a).trans pose, (beq_iff_eq.mp c).symm ▸ Carry.both bits alive⟩

/- Deliberately reconstruct from the stock operations alone. Nothing
   proved by the new product or contact experiments is used as a premise. -/
def certify (f : Facts) (edge : Link) (cs : List Certificate) (gs : Blocks)
    (steps : List Op) (out : Result) :=
  let s := steps.foldl (move gs edge) (initial f gs)
  verify f edge cs gs steps out && coversClaims gs && (s.live == mask) &&
    contains (s.atSeat 28) cell28 && contains (s.atSeat 153) cell153

theorem certified {f : Facts} {edge : Link} {cs : List Certificate}
    {steps : List Op} {out : Result} (real : Real f b) (seams : Seams edge b)
    (h : certify f edge cs gs steps out = true) : b 28 ≠ 894 := by
  simp only [certify,verify,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨checked,equal⟩,_⟩,claims⟩,alive⟩,src⟩,dst⟩ := h
  have all : AllCovered b (bodies gs) := equal.symm ▸ groups_sound real checked
  have good := steps_sound real seams all (initial_safe real) steps
  have live : Complete b gs mask := alive ▸ good.live
  exact excludes_894 all live (covered_claims claims)
    (contains_good live (good.tickets 28) src) (contains_good live (good.tickets 153) dst)

end Gold.Triple
#print axioms Gold.Triple.certified

#print axioms Gold.Triple.one_tuple
#print axioms Gold.Triple.pairs_pass
#print axioms Gold.Triple.triple_fails
#print axioms Gold.Triple.excludes_894
