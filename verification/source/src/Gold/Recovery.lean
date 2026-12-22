import Gold.Frames

/- Check *which* complete four-piece configurations disappeared, directly
   from the tables. Addresses and proof bytes are untrusted hints. A proof
   always uses the PREVIOUS table and never the one under examination. -/
namespace Gold.Recovery
open Frames LocalTree

abbrev Masks := Array (Array Nat)

structure Layer where
  target : Masks
  addr : ByteArray
  tape : ByteArray

def word (a : ByteArray) (i : Nat) :=
  if i+4 ≤ a.size then readU a i 4 else 0

def pointer (d : Catalogue) (s : Layer) (t a e u f : Nat) : Nat :=
  let r := Frames.index d t a e u
  let key := (r 0*(Stars.degree d t 1+1)+r 1)*(Stars.degree d t 2+1)+r 2
  word s.addr (word s.addr (4*t)+4*(48*key+f))

def justified (d : Catalogue) (learn : Bool) (s : Layer) (t a e u f : Nat) : Bool :=
  if h : f/3 < 16 then
    let x : Seat := ⟨f/3,by omega⟩
    let p := 6*t+2*(f%3)+hand x
    let k := pointer d s t a e u f
    k != 0 && LocalTree.visit d learn s.tape 36 (startRow x p a e u) x k != 0
  else false

def before (d : Catalogue) (learn : Bool) (t a e u : Nat) :=
  if learn then mask d t a e u else 2^48-1

def loss (d : Catalogue) (learn : Bool) (s : Layer) (t a e u : Nat) :=
  without (before d learn t a e u) (mask {d with stars := s.target} t a e u)

def repeatLabel (a e u : Nat) := a/3 == e/3 || a/3 == u/3 || e/3 == u/3

def clause (d : Catalogue) (learn : Bool) (s : Layer) (t a e u : Nat) : Bool :=
  if repeatLabel a e u then true else
    let changed := loss d learn s t a e u
    if changed == 0 then true else
      (List.range 48).all fun f =>
        !changed.testBit f || justified d learn s t a e u f

def sweep (d : Catalogue) (learn : Bool) (s : Layer) : Bool :=
  (List.range 160).all fun t =>
    d.mates[3*t]!.toList.all fun a =>
    d.mates[3*t+1]!.toList.all fun e =>
    d.mates[3*t+2]!.toList.all fun u => clause d learn s t a e u

def ready (d : Catalogue) :=
  Contacts.test d && registered d && Stars.widths d && Stars.projections d && Ring.geometry

def chain (d : Catalogue) (learn : Bool) (goal : Masks) : List Layer → Bool
  | [] => learn && d.stars == goal
  | s::ss => ready d && sweep d learn s && chain {d with stars := s.target} true goal ss

def checkAll (d : Catalogue) (gs : List Transport.Map) (ss : List Layer) : Bool :=
  Transport.covers gs && Survival.tableCheck d && registered d && chain d false d.stars ss

variable {d : Catalogue} {b : Board} {x : Seat} {a e u : Nat} {learn : Bool}
    {s : Layer} {gs : List Transport.Map}

theorem distinct (ok : Contacts.Complete d b) (geo : Contacts.mesh = true)
    (h : Describes b x a e u) : repeatLabel a e u = false := by
  have separate (i j : Nat) (si : i < 3) (sj : j < 3)
      (ne : i ≠ j) : select a e u i/3 ≠ select a e u j/3 := by
    obtain ⟨p,hp,eqp⟩ := side_exists x (b x) i si
    obtain ⟨q,hq,eqq⟩ := side_exists x (b x) j sj
    have pi := h p hp
    have qj := h q hq
    rw [eqp] at pi
    rw [eqq] at qj
    intro same
    rw [pi,qj] at same
    simp only [seen,Contacts.own] at same
    have seats := ok.unique _ _ same
    have fp := (Contacts.mesh_at geo x hp).2.1
    have fq := (Contacts.mesh_at geo x hq).2.1
    rw [seats,fq] at fp
    exact ne (eqp.symm.trans ((congrArg (fun k => side x (b x) k%3)
      (Option.some.inj fp).symm).trans eqq))
  have l : a/3 ≠ e/3 := separate 0 1 (by decide) (by decide) (by decide)
  have m : a/3 ≠ u/3 := separate 0 2 (by decide) (by decide) (by decide)
  have r : e/3 ≠ u/3 := separate 1 2 (by decide) (by decide) (by decide)
  simp [repeatLabel,l,m,r]

-- Changing a table cannot change the definition of the physical puzzle.
-- In particular it cannot change the orbit of a printed endpoint.
theorem replace (ok : Contacts.Complete d b) (target : Masks) :
    Contacts.Complete {d with stars := target} b := by
  have steps (p : Tour.Point) (n : Nat) :
      Tour.walk {d with stars := target} b p n = Tour.walk d b p n := by
    induction n with
    | zero => rfl
    | succ n ih => rw [Tour.walk,Tour.walk,ih]; rfl
  refine ⟨ok.unique,ok.handed,ok.bound,ok.seams,?_⟩
  intro p print y
  obtain ⟨n,k,hit⟩ := ok.tour p print y
  exact ⟨n,k,(steps _ n).trans hit⟩

theorem covered (rot : Transport.covers gs = true) (ok : Contacts.Complete d b)
    (x : Seat) : ∃ g y, Transport.Good g b ∧ g y = x ∧ y.val < 16 := by
  obtain ⟨valid,all⟩ := (Bool.and_eq_true _ _).mp rot
  obtain ⟨g,mem,found⟩ := List.any_eq_true.mp (List.all_eq_true.mp all x (List.mem_finRange x))
  obtain ⟨y,inside,atX⟩ := List.any_eq_true.mp found
  have small : (allSeats.take 16).all (fun w => w.val < 16) = true := by decide
  exact ⟨g,y,Transport.good (List.all_eq_true.mp valid _ mem) ok,eq_of_beq atX,
    of_decide_eq_true (List.all_eq_true.mp small y inside)⟩

theorem seat_frame (small : x.val < 16) (p : Pose) : frame x p = 3*x.val + p%6/2 := by
  simp only [frame,ite_eq_left (show x.val < 80 by omega),Nat.mod_eq_of_lt small]

theorem at_true_cell (ok : Valid d learn b) (h : Describes b x a e u)
    (small : x.val < 16) (s : Layer) :
    justified d learn s (tile (b x)) a e u (frame x (b x)) = false := by
  have key := seat_frame small (b x)
  have pos : frame x (b x)/3 = x.val := by omega
  have test : frame x (b x)/3 < 16 := by omega
  have same : (⟨frame x (b x)/3,by omega⟩ : Seat) = x := Fin.ext pos
  have pose : 6*tile (b x)+2*(frame x (b x)%3)+hand x = b x := by
    have handOK := (Nat.mod_mod_of_dvd (b x) (show 2 ∣ 6 by decide)).trans (ok.complete.handed x)
    have low : frame x (b x)%3 = b x%6/2 := by omega
    rw [low,← handOK,Nat.add_assoc,Nat.div_add_mod]
    exact Nat.div_add_mod (b x) 6
  simp only [justified,dite_eq_left test,same,pose,
    cannot_refute ok (true_star ok.complete h) s.tape,bne_self_eq_false,Bool.and_false]


def AllAllowed (d : Catalogue) := ∀ b, Contacts.Complete d b → Allowed d b

theorem loss_proof {t f : Nat} (nd : repeatLabel a e u = false)
    (pass : clause d learn s t a e u = true)
    (small : f < 48) (lost : (loss d learn s t a e u).testBit f = true) :
    justified d learn s t a e u f = true := by
  have nz : loss d learn s t a e u ≠ 0 := by
    intro eq
    rw [eq,Nat.zero_testBit] at lost
    contradiction
  simp [clause,nd,nz] at pass
  simpa [lost] using pass f small

-- The prior is quantified over ALL boards. In a later proof the true
-- neighbourhood may first have to move to the representative face.
theorem stage (rot : Transport.covers gs = true) (prior : learn = true → AllAllowed d)
    (base : ready d = true) (checked : sweep d learn s = true) :
    AllAllowed {d with stars := s.target} := by
  simp only [ready,Bool.and_eq_true] at base
  obtain ⟨⟨⟨⟨test,reg⟩,width⟩,proj⟩,corners⟩ := base
  have geo : Contacts.mesh = true := by
    simp only [Contacts.test,Bool.and_eq_true] at test
    exact test.1.1
  intro b board x a e u h
  have ok : Contacts.Complete d b := replace board d.stars
  obtain ⟨g,y,valid,rfl,small⟩ := covered rot ok x
  have moved := Transport.complete geo valid ok
  have trueAtY := rotate geo valid h
  have full : Valid d learn (Transport.pull g b) := by
    refine ⟨moved,test,corners,?_⟩
    intro use
    exact Stars.partial_view proj width moved.bound
      (full_stars moved test reg width (prior use _ moved))
  have sound := at_true_cell full trueAtY small s
  rw [valid.piece,valid.key] at sound
  have size : tile (b (g y)) < 160 := by
    exact (Nat.div_lt_iff_lt_mul (by decide : 0 < 6)).mpr (ok.bound (g y))
  have fsize : frame (g y) (b (g y)) < 48 := by
    rw [← valid.key,seat_frame small]
    omega
  have row := List.all_eq_true.mp checked _ (List.mem_range.mpr size)
  have mem (j : Nat) (lt : j < 3) := registered_member ok test reg h lt
  have ma : a ∈ d.mates[3*tile (b (g y))]!.toList := mem 0 (by decide)
  have me : e ∈ d.mates[3*tile (b (g y))+1]!.toList := mem 1 (by decide)
  have mu : u ∈ d.mates[3*tile (b (g y))+2]!.toList := mem 2 (by decide)
  have cut := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp row a ma) e me) u mu
  have original : (before d learn (tile (b (g y))) a e u).testBit (frame (g y) (b (g y))) = true := by
    unfold before
    split
    · next yes => exact prior yes b ok _ _ _ _ h
    · rw [Nat.testBit_two_pow_sub_one]; exact decide_eq_true fsize
  rw [← Bool.not_eq_false]
  intro removed
  have proved := loss_proof (distinct ok geo h) cut fsize ((without_bit _ _ _).mpr ⟨original,removed⟩)
  exact Bool.noConfusion (proved.symm.trans sound)


theorem chain_sound {ss : List Layer} {goal : Masks}
    (rot : Transport.covers gs = true) (prior : learn = true → AllAllowed d)
    (passed : chain d learn goal ss = true) :
    AllAllowed {d with stars := goal} := by
  induction ss generalizing d learn with
  | nil =>
    simp only [chain,Bool.and_eq_true,beq_iff_eq] at passed
    rw [← passed.2]
    exact prior passed.1
  | cons s tail ih =>
    simp only [chain,Bool.and_eq_true] at passed
    exact ih (d := {d with stars := s.target}) (learn := true) (fun _ => stage rot prior passed.1.1 passed.1.2) passed.2

variable {ss : List Layer} {rule : Chain.Rule} {path : Row}

theorem checked_tables (ok : Contacts.Complete d b) (pass : checkAll d gs ss = true) :
    Survival.FullStars d b ∧ Survival.tableCheck d = true := by
  simp only [checkAll,Bool.and_eq_true] at pass
  obtain ⟨⟨⟨rot,tables⟩,reg⟩,proofs⟩ := pass
  have live : AllAllowed d := chain_sound rot (by simp) proofs
  refine ⟨?_,tables⟩
  simp only [Survival.tableCheck,Bool.and_eq_true] at tables
  exact full_stars ok tables.1.1.1 reg tables.1.1.2 (live _ ok)

-- The only puzzle premise is the candidate physical board. In particular
-- none of these statements assumes a catalogue exclusion, wildcard,
-- vertex row, inventory pass or any intermediate domains sound.
open Chain

theorem no_rejection (ok : Contacts.Complete d b) (pass : checkAll d gs ss = true)
    (record : Checked (Survival.system rule d) path) (stopped : record.decision.child = none) :
    ¬ Holds b path :=
  (checked_tables ok pass).elim fun stars tables => Survival.no_rejection ok stars tables record stopped

theorem all_choices (ok : Contacts.Complete d b) (pass : checkAll d gs ss = true)
    (record : Prefix (Survival.system rule d) path) (consistent : Holds b path)
    (x : Seat) (issued : List Pose) (accounted : fullSplit (menu record.state.domains x) issued = true) :
    issued.Nodup ∧ b x ∈ issued :=
  (checked_tables ok pass).elim fun stars tables =>
    Survival.all_choices ok stars tables record consistent x issued accounted

theorem survives_from_empty (ok : Contacts.Complete d b) (pass : checkAll d gs ss = true)
    (trials : List Attempt) (choices : Holds b (trials.map Attempt.a)) {answer : Option Position}
    (accepted : Survival.followPath (Survival.system rule d) root trials = .ok answer) :
    ∃ last, answer = some last ∧ includes last.domains b ∧
      Restriction b (fun x => last.assigned[x.val]!) :=
  (checked_tables ok pass).elim fun stars tables =>
    Survival.survives_from_empty ok stars tables trials choices accepted

#print axioms checked_tables
#print axioms no_rejection
#print axioms all_choices
#print axioms survives_from_empty

end Gold.Recovery
