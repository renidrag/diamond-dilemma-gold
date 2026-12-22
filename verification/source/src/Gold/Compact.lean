import Gold.Ground

/- A certificate for the complement of an issued split.  No stored domain,
   closure, forced move or candidate count is a premise.  A failure to
   construct a proof cannot be represented as a successful leaf. -/
namespace Gold.Compact
open LocalTree

structure Query where
  seat : Seat
  kept : List Pose

def Missing (q : Query) (b : Board) := b q.seat ∉ q.kept

def permits (q : Query) (v : Lit) := v.1 != q.seat || !q.kept.contains v.2

def supported (d : Catalogue) (r : Row) (v : Lit) : Bool :=
  starAt d (claimed r) v.1 v.2 && [0,1,2].all fun j =>
    let y := neighbour v.1 j
    match claimed r y with
    | none => true
    | some p => starAt d (claimed r) y p

def extend (d : Catalogue) (q : Query) (r s : Row) : Option Row :=
  if Projection.joined s r && Projection.joined s s then
    let new := s.filter (fun v => vacant r v.1)
    let next := new ++ r
    if new.all (permits q) && new.all (supported d next) then some next else none
  else none

-- A seat can be split using a single known contact. A corner can be
-- split on a complete group of one to three cells. The sentinel denoting
-- an unlisted fan is none, which is different from an empty group.
def splitAtSeat (d : Catalogue) (r : Row) (x : Seat) : Option Group :=
  if vacant r x then (options d r x).map (fun ps => ps.map (fun p => [(x,p)]))
  else none

def splitAtFan (d : Catalogue) (r : Row) (x : Seat) (j : Nat) : Option Group :=
  match claimed r x, claimed r (leftSeat x j), claimed r (rightSeat x j) with
  | some p,some u,some v => fan d x p j u v
  | _,_,_ => none

def eachRow (f : Row → Nat → Nat) : Group → Nat → Nat
  | [],k => k
  | s::ss,k =>
    let n := f s k
    if n == 0 then 0 else eachRow f ss n

def expand (d : Catalogue) (q : Query) (r : Row) (g : Option Group)
    (child : Row → Nat → Nat) (k : Nat) : Nat :=
  match g with
  | none => 0
  | some rows => eachRow child (rows.filterMap (extend d q r)) k

def visit (d : Catalogue) (q : Query) (data : ByteArray) : Nat → Row → Nat → Nat
  | 0,_,_ => 0
  | n+1,r,k =>
    let op := LocalTree.read data k
    if h : op < 160 then
      expand d q r (splitAtSeat d r ⟨op,h⟩) (visit d q data n) (k+1)
    else
      let id := LocalTree.read data (k+1)
      if hy : id < 160 then
        let y : Seat := ⟨id,hy⟩
        if op < 193 then
          if closedAt d (claimed r) 5280 y (op-160) && allSeats.any (vacant r)
          then k+2 else 0
        else if op < 196 then
          expand d q r (splitAtFan d r y (op-193)) (visit d q data n) (k+2)
        else 0
      else 0

def accept (d : Catalogue) (r : Row) (q : Query) (data : ByteArray) :=
  data.size != 0 && visit d q data 161 r 0 == data.size

variable {b : Board} {d : Catalogue} {r s : Row} {q : Query} {g : Group}

theorem supported_true (ok : Physical d b) (hr : Holds b r)
    (v : Lit) (h : b v.1 = v.2) : supported d r v = true := by
  simp only [supported, ← h, ok.stars _ (restrict_true hr), Bool.true_and, List.all_eq_true]
  intro j _
  split
  · rfl
  · rename_i p hp
    rw [← claimed_actual hr hp, ok.stars _ (restrict_true hr)]

theorem extend_true (ok : Physical d b) (board : Contacts.Complete d b)
    (hr : Holds b r) (hs : Holds b s) (miss : Missing q b) :
    ∃ t, extend d q r s = some t ∧ Holds b t := by
  let new := s.filter (fun v => vacant r v.1)
  have fresh : Holds b new := fun v hv => hs v (List.mem_filter.mp hv).1
  have both : Holds b (new ++ r) := by
    intro v hv
    exact (List.mem_append.mp hv).elim (fresh v) (hr v)
  have allowed : new.all (permits q) = true := by
    refine List.all_eq_true.mpr fun v hv => ?_
    by_cases eq : v.1 = q.seat
    · have hp : v.2 = b q.seat := by rw [← fresh v hv,eq]
      simp [permits,eq,hp,show b q.seat ∉ q.kept from miss]
    · simp [permits,eq]
  have stars : new.all (supported d (new ++ r)) = true :=
    List.all_eq_true.mpr fun v hv => supported_true ok both v (fresh v hv)
  refine ⟨_,?_,both⟩
  simp only [extend,all_join board hs hr,all_join board hs hs,Bool.true_and,ite_true]
  change (if new.all (permits q) && new.all (supported d (new ++ r)) then _ else _) = _
  rw [allowed,stars]
  rfl

theorem all_fail {f : Row → Nat → Nat}
    (mem : s ∈ g) (fail : ∀ i, f s i = 0) (k : Nat) : eachRow f g k = 0 := by
  induction g generalizing k with
  | nil => cases mem
  | cons a as ih =>
    by_cases eq : s = a
    · subst a
      simp [eachRow,fail]
    · have h := (List.mem_cons.mp mem).resolve_left eq
      simp [eachRow,ih h]

theorem expand_fail (ok : Physical d b) (board : Contacts.Complete d b)
    (hr : Holds b r) (miss : Missing q b) {g' : Option Group}
    (cover : ∀ group, g' = some group → Covers b group)
    {f : Row → Nat → Nat} (fail : ∀ t, Holds b t → ∀ i, f t i = 0)
    (k : Nat) : expand d q r g' f k = 0 := by
  cases g' with
  | none => rfl
  | some group =>
    obtain ⟨s,mem,hs⟩ := cover _ rfl
    obtain ⟨t,hit,ht⟩ := extend_true ok board hr hs miss
    exact all_fail (List.mem_filterMap.mpr ⟨s,mem,hit⟩) (fail t ht) k

theorem cannot_skip (ok : Physical d b) (valid : Valid d true b)
    (hr : Holds b r) (miss : Missing q b) (data : ByteArray) (fuel k : Nat) :
    visit d q data fuel r k = 0 := by
  induction fuel generalizing r k with
  | zero => rfl
  | succ n ih =>
    simp only [visit]
    split
    · refine expand_fail ok valid.complete hr miss ?_ (fun t ht i => ih ht i) _
      intro group hit
      unfold splitAtSeat at hit
      split at hit
      · obtain ⟨ps,got,rfl⟩ := Option.map_eq_some_iff.mp hit
        exact ⟨_,List.mem_map.mpr ⟨_,included valid hr got,rfl⟩,by simp [Holds]⟩
      · cases hit
    split
    · split
      · split
        · rename_i yes
          obtain ⟨loop,left⟩ := (Bool.and_eq_true _ _).mp yes
          obtain ⟨z,_,unused⟩ := List.any_eq_true.mp left
          have emp : ∃ z, claimed r z = none := ⟨z,by simpa [vacant] using unused⟩
          rw [ok.noShort _ (restrict_true hr) emp] at loop
          cases loop
        · rfl
      · split
        · rename_i small
          refine expand_fail ok valid.complete hr miss ?_ (fun t ht i => ih ht i) _
          intro group hit
          unfold splitAtFan at hit
          split at hit
          · rename_i p u v hp hu hv
            rw [← claimed_actual hr hp,← claimed_actual hr hu,← claimed_actual hr hv] at hit
            exact ok.fans _ _ (by simp; omega) _ hit
          · cases hit
        · rfl
    · rfl

variable {gs : List Transport.Map} {ss : List Recovery.Layer} {data : ByteArray}

theorem coverage (answer : Line.Answer d b) (pass : Ground.audit d gs ss = true)
    (hr : Holds b r) (accepted : accept d r q data = true) : b q.seat ∈ q.kept := by
  obtain ⟨raw,proofs⟩ := (Bool.and_eq_true _ _).mp pass
  have board := Line.complete ⟨answer,raw⟩
  obtain ⟨stars,tables⟩ := Recovery.checked_tables board proofs
  have ok := (Survival.legal (rule := .schedule80) board stars tables).board
  simp only [Survival.tableCheck,Ring.lists,Bool.and_eq_true] at tables
  have valid : Valid d true b := ⟨board,tables.1.1.1,tables.2.1,fun _ => ok.stars⟩
  apply Classical.byContradiction
  intro miss
  obtain ⟨nonzero,eq⟩ := (Bool.and_eq_true _ _).mp accepted
  have bad := cannot_skip (d := d) (q := q) ok valid hr miss data 161 0
  rw [bad] at eq
  simp [← eq_of_beq eq] at nonzero

-- Bind all issued children to their actual parent without retaining a
-- trace of domains. Exporting consumes exactly the next expected path.
inductive Event where
  | emit
  | split (query : Query) (data : ByteArray)

def children (r : Row) (q : Query) := q.kept.map fun p => (q.seat,p)::r

def run (d : Catalogue) : List Event → Group → Group → Bool
  | [],todo,exits => todo.isEmpty && exits.isEmpty
  | _::_,[],_ => false
  | .emit::_,_::_,[] => false
  | .emit::es,r::rs,out::outs => decide (r = out) && run d es rs outs
  | .split q data::es,r::rs,exits =>
    vacant r q.seat && decide q.kept.Nodup && accept d r q data &&
      run d es (children r q ++ rs) exits

theorem run_covers (answer : Line.Answer d b) (pass : Ground.audit d gs ss = true)
    (events : List Event) {todo exits : Group} (root : Covers b todo)
    (yes : run d events todo exits = true) : Covers b exits := by
  induction events generalizing todo exits with
  | nil =>
    obtain ⟨r,mem,_⟩ := root
    cases todo with
    | nil => cases mem
    | cons => simp [run] at yes
  | cons ev es ih =>
    obtain ⟨r,mem,holds⟩ := root
    cases todo with
    | nil => cases mem
    | cons w ws =>
      cases ev with
      | emit =>
        cases exits with
        | nil => cases yes
        | cons out outs =>
          simp only [run,Bool.and_eq_true,decide_eq_true_eq] at yes
          rcases List.mem_cons.mp mem with h | h
          · exact ⟨r,List.mem_cons.mpr (.inl (h.trans yes.1)),holds⟩
          · obtain ⟨z,hz,hb⟩ := ih ⟨r,h,holds⟩ yes.2
            exact ⟨z,List.mem_cons_of_mem _ hz,hb⟩
      | split query tape =>
        simp only [run,Bool.and_eq_true] at yes
        refine ih ?_ yes.2
        rcases List.mem_cons.mp mem with h | h
        · subst r
          have keep := coverage answer pass holds yes.1.2
          exact ⟨_,List.mem_append.mpr (.inl (List.mem_map.mpr ⟨_,keep,rfl⟩)),
            add_actual holds query.seat⟩
        · exact ⟨_,List.mem_append.mpr (.inr h),holds⟩

theorem job_covers (answer : Line.Answer d b) (pass : Ground.audit d gs ss = true)
    (hr : Holds b r) {events : List Event} {exits : Group}
    (yes : run d events [r] exits = true) : Covers b exits :=
  run_covers answer pass events ⟨r,List.mem_cons_self,hr⟩ yes

theorem closed_job (answer : Line.Answer d b) (pass : Ground.audit d gs ss = true)
    {events : List Event} (yes : run d events [r] [] = true) : ¬ Holds b r := by
  intro h
  obtain ⟨_,mem,_⟩ := job_covers answer pass h yes
  cases mem

#print axioms job_covers
#print axioms closed_job

#print axioms coverage
end Gold.Compact
