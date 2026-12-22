import Gold.Fan

/- One implication from a hypothetical complete board to repeated
   accepted transitions. The full four-piece table remains an explicit
   static obligation, independently tested outside this theorem.
   No premise mentions a post-filter menu or the branch history. -/
namespace Gold.Survival
open Chain

def system (rule : Rule) (d : Catalogue) : Chain.System :=
  ⟨rule,d,linksFrom (slotCodes d)⟩

def tableCheck (d : Catalogue) :=
  Contacts.test d && Stars.widths d && Stars.projections d && Ring.lists d

def FullStars (d : Catalogue) (b : Board) :=
  ∀ x, starAt d (Tour.full b) x (b x) = true

variable {rule : Rule} {d : Catalogue} {b : Board} {path : Row}

theorem legal (complete : Contacts.Complete d b) (static : FullStars d b)
    (checked : tableCheck d = true) : Legal (system rule d) b := by
  simp only [tableCheck,Bool.and_eq_true] at checked
  obtain ⟨⟨⟨contacts,width⟩,masks⟩,corners⟩ := checked
  have stars := Stars.partial_view masks width complete.bound static
  exact ⟨⟨complete.unique,complete.handed,Contacts.fits complete contacts,stars,
           Ring.fan_safe complete contacts stars corners,fun _ => Tour.no_short complete.tour⟩,
           complete.bound,complete.seams⟩

-- These two statements apply directly to the typed objects carried by
-- the reader. The first covers all three possible stopping stages.
theorem no_rejection (complete : Contacts.Complete d b) (static : FullStars d b)
    (tables : tableCheck d = true) (record : Checked (system rule d) path)
    (stopped : record.decision.child = none) : ¬ Holds b path :=
  rejected record stopped (legal complete static tables)

theorem all_choices (complete : Contacts.Complete d b) (static : FullStars d b)
    (tables : tableCheck d = true) (record : Prefix (system rule d) path)
    (consistent : Holds b path) (x : Seat) (issued : List Pose)
    (accounted : fullSplit (menu record.state.domains x) issued = true) :
    issued.Nodup ∧ b x ∈ issued :=
  next_split record accounted (legal complete static tables) consistent

-- An alternative statement as an ordinary recursive function on a flat
-- sequence, with exactly the same step checker as the streaming reader.
-- A malformed suffix after a proved rejection is not an accepted trace.
def followPath (s : Chain.System) (p : Position) : List Attempt → Except String (Option Position)
  | [] => .ok (some p)
  | t::ts =>
    match check s p t with
    | .error msg => .error msg
    | .ok r =>
      match r.child with
      | none => if ts.isEmpty then .ok none else .error "attempt below a rejection"
      | some next => followPath s next ts

theorem follow_safe {s : Chain.System} (ok : Legal s b) (trials : List Attempt)
    {p : Position} (inc : KeptAt b p) (agree : Holds b (trials.map Attempt.a))
    {answer : Option Position} (pass : followPath s p trials = .ok answer) :
    ∃ last, answer = some last ∧ KeptAt b last := by
  induction trials generalizing p with
  | nil =>
    have eq : some p = answer := by simpa [followPath] using pass
    exact ⟨p,eq.symm,inc⟩
  | cons t ts ih =>
    rw [followPath] at pass
    cases h : check s p t with
    | error err => rw [h] at pass; cases pass
    | ok outcome =>
      have here : b t.a.1 = t.a.2 := agree t.a (by simp)
      have rest : Holds b (ts.map Attempt.a) := fun x hx => agree x (List.mem_cons_of_mem _ hx)
      obtain ⟨next,eq,live⟩ := step_safe ok inc here h
      simp only [h,eq] at pass
      exact ih live rest pass

theorem survives_from_empty (complete : Contacts.Complete d b) (static : FullStars d b)
    (tables : tableCheck d = true) (trials : List Attempt)
    (choices : Holds b (trials.map Attempt.a)) {answer : Option Position}
    (accepted : followPath (system rule d) root trials = .ok answer) :
    ∃ last, answer = some last ∧ includes last.domains b ∧
      Restriction b (fun x => last.assigned[x.val]!) := by
  have ok := legal (rule := rule) complete static tables
  have first := (opening (system rule d)).invariant b ok (by simp [Holds])
  exact follow_safe ok trials first choices accepted

#print axioms legal
#print axioms no_rejection
#print axioms all_choices
#print axioms survives_from_empty

end Gold.Survival
