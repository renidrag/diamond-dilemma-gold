import Gold.Waves

/- Checked transitions for both rules. A prefix carries the implication
   for arbitrary hypothetical boards, never a particular witness. The
   proof fields are erased. None of this code runs inside the solver. -/
namespace Gold.Chain

inductive Rule where
  | fast32
  | schedule80
  deriving BEq, Repr

structure System where
  rule : Rule
  d : Catalogue
  edge : Link

structure Position where
  assigned : Array (Option Pose)
  domains : Options

def root : Position := ⟨original.fixed,start⟩

structure Inventory where
  m : Snapshot
  cs : List Certificate
  gs : Blocks
  ops : List Op
  out : Result

structure Attempt where
  a : Lit
  losses : List Loss
  stock : Option Inventory

def premises (s : System) (m : Snapshot) :=
  match s.rule with
  | .fast32 => facts s.d m
  | .schedule80 => ReplyPair.extend s.d m

def project (s : System) (parent : Position) (m : Snapshot) (out : Seat → List Pose) :=
  let ws := match s.rule with
    | .fast32 => []
    | .schedule80 => schedule parent.assigned m
  followWaves s.d (Vector.ofFn out) ws

structure Decision where
  child : Option Position
  events : List Event

def afterStock (s : System) (parent : Position) (m : Snapshot) : Result → Decision
  | none => ⟨none,[]⟩
  | some out =>
    let r := project s parent m out
    ⟨r.result.map (fun v => ⟨m.fixed,v⟩),r.events⟩

-- .error always means the certificate failed. The only genuine rejection
-- is an .ok decision with no child. An incomplete proof never closes work.
def check (s : System) (parent : Position) (t : Attempt) : Except String Decision :=
  let v := picked parent.domains t.a
  match t.stock with
  | none =>
    if early s.d v t.losses then .ok ⟨none,[]⟩ else .error "unproved early rejection"
  | some z =>
    if entrance s.d v z.m t.losses then
      if verify (premises s z.m) s.edge z.cs z.gs z.ops z.out then
        .ok (afterStock s parent z.m z.out)
      else .error "inventory certificate failed"
    else .error "unproved inventory input"

structure Legal (s : System) (b : Board) : Prop where
  board : Physical s.d b
  bound : Bounded b
  seams : Seams s.edge b

def KeptAt (b : Board) (p : Position) :=
  includes p.domains b ∧ Restriction b (fun x => p.assigned[x.val]!)

def Alive (b : Board) (z : Decision) := ∃ p, z.child = some p ∧ KeptAt b p

variable {s : System} {b : Board} {m : Snapshot} {p : Position} {t : Attempt} {z : Decision}

theorem facts_safe (ok : Legal s b) (inc : Incoming m b) : Real (premises s m) b := by
  unfold premises
  split
  · exact physical_real ok.board inc
  · exact ReplyPair.real ok.board inc

theorem afterStock_safe (ok : Legal s b) (inc : Incoming m b)
    {answer : Result} (retained : Survives b answer) (parent : Position) :
    Alive b (afterStock s parent m answer) := by
  cases answer with
  | none => exact False.elim retained
  | some out =>
    have live : includes (Vector.ofFn out) b := by
      intro x
      simpa only [Vector.getElem_ofFn] using (retained x)
    have proj : Preserved b (project s parent m out).result := waves_safe ok.board live _
    obtain ⟨v,h,hv⟩ := proj
    refine ⟨⟨m.fixed,v⟩,?_,hv,inc.fixed⟩
    simp only [afterStock,h,Option.map_some]

theorem step_safe (ok : Legal s b) (inc : KeptAt b p) (matchesChoice : b t.a.1 = t.a.2)
    (accepted : check s p t = .ok z) : Alive b z := by
  have live := pick_safe inc.1 matchesChoice
  simp only [check] at accepted
  split at accepted
  · simp [early_safe ok.board ok.bound live] at accepted
  · split at accepted
    · rename_i entered
      split at accepted
      · rename_i checked
        have inc' := entrance_safe ok.board ok.bound live entered
        have stock := verify_sound (facts_safe ok inc') ok.seams checked
        injection accepted with h
        rw [← h]
        exact afterStock_safe ok inc' stock p
      · cases accepted
    · cases accepted

-- Exact typed invariant used by the replay reader. The only assumptions
-- acquired while descending are the attempted literals in reverse order.
structure Prefix (s : System) (path : Row) where
  state : Position
  invariant : ∀ b, Legal s b → Holds b path → KeptAt b state

def opening (s : System) : Prefix s [] :=
  ⟨root,fun _ ok _ => ⟨start_safe ok.board ok.bound,by
    intro x q h
    have lt : x.val < (Array.replicate 160 (none : Option Pose)).size := by simp
    change (Array.replicate 160 (none : Option Pose))[x.val]! = some q at h
    have no : (Array.replicate 160 (none : Option Pose))[x.val]! = none := by
      exact (getElem!_pos (Array.replicate 160 (none : Option Pose)) x.val lt).trans
        (Array.getElem_replicate lt)
    cases no.symm.trans h⟩⟩

variable {path : Row}

structure Checked (s : System) (path : Row) where
  decision : Decision
  valid : ∀ b, Legal s b → Holds b path → Alive b decision

def advance (parent : Prefix s path) (trial : Attempt) :
    Except String (Checked s (trial.a :: path)) :=
  match h : check s parent.state trial with
  | .error e => .error e
  | .ok result => .ok ⟨result,fun b ok consistent =>
    step_safe ok (parent.invariant b ok (fun _ mem => consistent _ (List.mem_cons_of_mem _ mem)))
      (consistent _ List.mem_cons_self) h⟩

def descend (r : Checked s path) (h : r.decision.child = some p) : Prefix s path :=
  ⟨p, by
    intro b ok consistent
    obtain ⟨q,hq,good⟩ := r.valid b ok consistent
    exact (Option.some.inj (hq.symm.trans h)) ▸ good⟩

theorem rejected (r : Checked s path) (h : r.decision.child = none)
    (ok : Legal s b) : ¬ Holds b path := by
  intro consistent
  obtain ⟨_,hq,_⟩ := r.valid b ok consistent
  simp [h] at hq

theorem next_split (parent : Prefix s path) {x : Seat} {issued : List Pose}
    (split : fullSplit (menu parent.state.domains x) issued = true)
    (ok : Legal s b) (consistent : Holds b path) : issued.Nodup ∧ b x ∈ issued := by
  obtain ⟨once,all⟩ := split_exact split
  exact ⟨once,(all _).mp ((parent.invariant b ok consistent).1 x)⟩

#print axioms opening
#print axioms step_safe
#print axioms advance
#print axioms descend
#print axioms rejected
#print axioms next_split

end Gold.Chain
