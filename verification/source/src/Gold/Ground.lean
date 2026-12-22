import Gold.Line

/- The complete implication, in the model of printed slots and undirected
   connectedness. All conditions on the archive are executable. -/
namespace Gold.Ground
open Chain

def audit (d : Catalogue) (gs : List Transport.Map) (ss : List Recovery.Layer) :=
  Line.diagram d && Recovery.checkAll d gs ss

variable {d : Catalogue} {b : Board} {gs : List Transport.Map} {ss : List Recovery.Layer}
    {rule : Rule} {path : Row}

theorem conditions (answer : Line.Answer d b) (pass : audit d gs ss = true) :
    Legal (Survival.system rule d) b := by
  obtain ⟨raw,proofs⟩ := (Bool.and_eq_true _ _).mp pass
  have good := Line.complete ⟨answer,raw⟩
  obtain ⟨stars,tables⟩ := Recovery.checked_tables good proofs
  exact Survival.legal good stars tables

-- All intermediate states refer to the SAME proposed solution and parent.
-- In particular neither a new fixed placement nor the restrictions after
-- conditional inventory can be assumed to prove the other.
theorem inventory (answer : Line.Answer d b) (pass : audit d gs ss = true)
    (parent : Prefix (Survival.system rule d) path) {a : Lit} {edits : List Loss}
    {z : Inventory} {decision : Decision} (agree : Holds b (a::path))
    (accepted : check (Survival.system rule d) parent.state ⟨a,edits,some z⟩ = .ok decision) :
    KeptAt b parent.state ∧ includes (picked parent.state.domains a) b ∧
    Incoming z.m b ∧ Survives b z.out ∧ Alive b decision := by
  have ok := conditions (rule := rule) answer pass
  have here := parent.invariant b ok (fun v mem => agree v (List.mem_cons_of_mem _ mem))
  have chosen := agree a List.mem_cons_self
  have live := pick_safe (a := a) here.1 chosen
  have last := step_safe (t := ⟨a,edits,some z⟩) ok here chosen accepted
  simp only [check] at accepted
  split at accepted
  · rename_i entered
    split at accepted
    · rename_i checked
      have inc := entrance_safe ok.board ok.bound live entered
      exact ⟨here,live,inc,verify_sound (facts_safe ok inc) ok.seams checked,last⟩
    · cases accepted
  · cases accepted

theorem no_rejection (answer : Line.Answer d b) (pass : audit d gs ss = true)
    (record : Checked (Survival.system rule d) path) (stop : record.decision.child = none) :
    ¬ Holds b path :=
  rejected record stop (conditions answer pass)

theorem all_choices (answer : Line.Answer d b) (pass : audit d gs ss = true)
    (record : Prefix (Survival.system rule d) path) (consistent : Holds b path)
    (x : Seat) (issued : List Pose) (accounted : fullSplit (menu record.state.domains x) issued = true) :
    issued.Nodup ∧ b x ∈ issued :=
  next_split record accounted (conditions answer pass) consistent

theorem survives_from_empty (answer : Line.Answer d b) (pass : audit d gs ss = true)
    (trials : List Attempt) (choices : Holds b (trials.map Attempt.a)) {out : Option Position}
    (accepted : Survival.followPath (Survival.system rule d) root trials = .ok out) :
    ∃ last, out = some last ∧ includes last.domains b ∧
      Restriction b (fun x => last.assigned[x.val]!) := by
  have ok := conditions (rule := rule) answer pass
  exact Survival.follow_safe ok trials
    ((opening _).invariant b ok (by simp [Holds])) choices accepted

-- Scope of the opening symmetry. For a continuation its fixed condition
-- has to survive the chosen rotation. The unrestricted case has no pins.
def Stable (gs : List Transport.Map) (pins : Row) :=
  ∀ g ∈ gs, ∀ b, Holds b pins → Holds (Transport.pull g b) pins

theorem empty_stable (gs : List Transport.Map) : Stable gs [] := by
  simp [Stable,Holds]

def key (y : Seat) (p : Pose) := 6*y.val + 2*(p%6/2)

theorem representative (answer : Line.Answer d b) (pass : audit d gs ss = true)
    {pins : Row} (fixed : Holds b pins) (stable : Stable gs pins) :
    ∃ g ∈ gs, ∃ y : Seat, y.val < 16 ∧
      tile (Transport.pull g b y) = 22 ∧ Holds (Transport.pull g b) pins ∧
      Legal (Survival.system rule d) (Transport.pull g b) ∧
      ∃ k < 48, key y (Transport.pull g b y) = 2*k ∧
        ∀ h ∈ gs, ∀ z : Seat, z.val < 16 → tile (Transport.pull h b z) = 22 →
          key z (Transport.pull h b z) = 2*k := by
  obtain ⟨raw,proofs⟩ := (Bool.and_eq_true _ _).mp pass
  have ok := Line.complete ⟨answer,raw⟩
  have geo := ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp raw).1).1
  have rot : Transport.covers gs = true := by
    simp only [Recovery.checkAll,Bool.and_eq_true] at proofs
    exact proofs.1.1.1
  obtain ⟨x,t⟩ := Contacts.each_tile ok (t := 22) (by decide)
  obtain ⟨valid,all⟩ := (Bool.and_eq_true _ _).mp rot
  obtain ⟨g,mem,found⟩ := List.any_eq_true.mp (List.all_eq_true.mp all x (List.mem_finRange x))
  obtain ⟨y,inside,eq⟩ := List.any_eq_true.mp found
  have small : (allSeats.take 16).all (fun w => w.val < 16) = true := by decide
  have bound : y.val < 16 := of_decide_eq_true (List.all_eq_true.mp small y inside)
  have good := Transport.good (List.all_eq_true.mp valid g mem) ok
  have atX := eq_of_beq eq
  have moved := Transport.complete geo good ok
  obtain ⟨stars,tables⟩ := Recovery.checked_tables moved proofs
  have first := good.key y
  rw [atX,Recovery.seat_frame bound] at first
  refine ⟨g,mem,y,bound,by rw [good.piece,atX,t],stable _ mem _ fixed,
    Survival.legal moved stars tables,frame x (b x),?_,?_,?_⟩
  · omega
  · unfold key
    omega
  · intro h hm z sz tile23
    have other := Transport.good (List.all_eq_true.mp valid h hm) ok
    rw [other.piece] at tile23
    have unique := ok.unique _ _ (tile23.trans t.symm)
    have last := other.key z
    rw [unique,Recovery.seat_frame sz] at last
    unfold key
    omega

#print axioms conditions
#print axioms inventory
#print axioms no_rejection
#print axioms all_choices
#print axioms survives_from_empty
#print axioms representative

end Gold.Ground
