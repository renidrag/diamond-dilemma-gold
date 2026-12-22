/- Offline conditional-inventory calculus. No solver data structures.

A legal board supplies one actual pose per seat. The imported physical
premises are isolated in Real. In particular, an answer to a bounded
query is NOT a premise. The checker reconstructs the complete local
menu before deciding whether a forced move or a split was justified.
Rows are stored with the most recent commitment first.
-/
namespace Gold

abbrev Seat := Fin 160
abbrev Pose := Nat
abbrev Lit := Seat × Pose
abbrev Row := List Lit
abbrev Group := List Row
abbrev Board := Seat → Pose

def tile (p : Pose) := p / 6
def Holds (b : Board) (r : Row) : Prop := ∀ v ∈ r, b v.1 = v.2
def Covers (b : Board) (g : Group) : Prop := ∃ r ∈ g, Holds b r
def AllCovered (b : Board) (gs : List Group) : Prop := ∀ g ∈ gs, Covers b g

structure Choice where
  pose : Pose
  -- One disjunction of possible fillings for each required corner.
  corners : List (List Row) := []

inductive Reason where
  | seam (x y : Seat)
  | star
  | loop
  deriving Repr, Inhabited

structure Facts where
  menu : Seat → List Pose
  -- 'none' means the requested contact does not exist in this context.
  contact : Row → Seat → Seat → Option (List Choice)
  impossible : Row → Reason → Bool

/-- Explicit boundary of this theorem. No facts about conditional stock,
    fork sizes, live rows or the worker's decisions occur here. -/
structure Real (f : Facts) (b : Board) : Prop where
  unique : ∀ x y, tile (b x) = tile (b y) → x = y
  present : ∀ x, b x ∈ f.menu x
  geometry : ∀ r y z cs, Holds b r → f.contact r y z = some cs →
    ∃ c ∈ cs, c.pose = b z ∧ AllCovered b c.corners
  openPaths : ∀ r reason, Holds b r → f.impossible r reason = false

def compatible (v w : Lit) : Bool :=
  if v.1 = w.1 then decide (v.2 = w.2) else decide (tile v.2 ≠ tile w.2)

def available (f : Facts) (r : Row) (v : Lit) : Bool :=
  decide (v.2 ∈ f.menu v.1) && r.all (compatible v)

def eligible (f : Facts) (r : Row) (z : Seat) (c : Choice) : Bool :=
  available f r (z,c.pose) &&
    c.corners.all fun paths => paths.any fun path => path.all (available f r)

-- A complete recomputation, including every alternative for each fan.
def replies (f : Facts) (r : Row) (y z : Seat) : Option (List Pose) :=
  (f.contact r y z).map fun choices => (choices.filter (eligible f r z)).map Choice.pose

variable {f : Facts} {b : Board}

theorem compatible_true (ok : Real f b) {v w : Lit}
    (hv : b v.1 = v.2) (hw : b w.1 = w.2) : compatible v w = true := by
  unfold compatible
  split
  · rename_i h
    exact decide_eq_true (hv.symm.trans ((congrArg b h).trans hw))
  · rename_i h
    apply decide_eq_true
    intro eq
    apply h
    exact ok.unique _ _ (by rw [hv, hw, eq])

theorem available_true (ok : Real f b) {r : Row} (hr : Holds b r)
    {v : Lit} (hv : b v.1 = v.2) : available f r v = true := by
  apply Bool.and_eq_true_iff.mpr
  exact ⟨decide_eq_true (hv ▸ ok.present v.1),
         List.all_eq_true.mpr fun w h => compatible_true ok hv (hr w h)⟩

theorem replies_cover (ok : Real f b) {r : Row} (hr : Holds b r)
    {y z : Seat} {ps : List Pose} (h : replies f r y z = some ps) : b z ∈ ps := by
  unfold replies at h
  cases src : f.contact r y z with
  | none => simp [src] at h
  | some cs =>
    simp only [src, Option.map_some, Option.some.injEq] at h
    subst ps
    obtain ⟨c, hc, pose, corners⟩ := ok.geometry r y z cs hr src
    refine List.mem_map.mpr ⟨c,List.mem_filter.mpr ⟨hc,?_⟩,pose⟩
    refine Bool.and_eq_true_iff.mpr ⟨available_true ok hr pose.symm, List.all_eq_true.mpr ?_⟩
    intro g hg
    obtain ⟨row, member, live⟩ := corners g hg
    exact List.any_eq_true.mpr ⟨row, member, List.all_eq_true.mpr
      fun v hv => available_true ok hr (live v hv)⟩

def addClaims (r : Row) (z : Seat) (ps : List Pose) : Group :=
  ps.map fun p => (z,p)::r

theorem add_covers {r : Row} (hr : Holds b r) {z : Seat} {ps : List Pose}
    (member : b z ∈ ps) : Covers b (addClaims r z ps) := by
  refine ⟨(z,b z)::r,List.mem_map.mpr ⟨b z,member,rfl⟩,?_⟩
  intro v hv
  rcases List.mem_cons.mp hv with h|h
  · subst v; rfl
  · exact hr _ h

/-- Check a bounded reply against the full independent list. At the cap
    no force or split is licensed. A deferred fork is checked AGAIN
    against the current parent, allowing later commitments to reduce it. -/
inductive Action where
  | ask (y z : Seat) (cap : Nat) (offered : List Pose)
  | fork (y z : Seat) (both : List Pose)
  | cut (why : Reason)
  | spent
  | keep
  deriving Repr, Inhabited

def subset (xs ys : List Pose) := xs.all fun p => decide (p ∈ ys)

def replaceHead (f : Facts) (r : Row) : Action → Option Group
  | .ask y z cap offered => do
      let ps ← replies f r y z
      if (cap = 2 ∨ cap = 3) ∧ offered.Nodup ∧
          offered.length = min ps.length cap ∧ subset offered ps then
        if offered.length < cap then
          if subset ps offered then
            if offered.length ≤ 1 then some (addClaims r z offered) else some [r]
          else none
        else some [r]
      else none
  | .fork y z both => do
      let ps ← replies f r y z
      if both.Nodup ∧ both.length = 2 ∧ subset ps both then
        some (addClaims r z both)
      else none
  | .cut reason => if f.impossible r reason then some [] else none
  | .spent => if r.all (fun v => r.all (compatible v)) then none else some []
  | .keep => some [r]

theorem subset_member {xs ys : List Pose} (h : subset xs ys = true) {p : Pose}
    (hp : p ∈ xs) : p ∈ ys :=
  of_decide_eq_true (List.all_eq_true.mp h p hp)

theorem single_cover {r : Row} (hr : Holds b r) : Covers b [r] :=
  ⟨r,by simp,hr⟩

theorem replacement_sound (ok : Real f b) {r : Row} (hr : Holds b r)
    {a : Action} {next : Group} (h : replaceHead f r a = some next) : Covers b next := by
  cases a with
  | keep => simp [replaceHead] at h; subst next; exact single_cover hr
  | cut why => simp [replaceHead, ok.openPaths r why hr] at h
  | spent =>
    have good : r.all (fun v => r.all (compatible v)) = true :=
      List.all_eq_true.mpr fun v hv => List.all_eq_true.mpr fun w hw =>
        compatible_true ok (hr _ hv) (hr _ hw)
    simp [replaceHead, good] at h
  | fork y z both =>
    cases src : replies f r y z with
    | none => simp [replaceHead,src] at h
    | some ps =>
      have mem := replies_cover ok hr src
      simp only [replaceHead,src,Option.bind_eq_bind,Option.bind_some] at h
      split at h
      · rename_i good
        cases h
        exact add_covers hr (subset_member good.2.2 mem)
      · contradiction
  | ask y z cap offered =>
    cases src : replies f r y z with
    | none => simp [replaceHead,src] at h
    | some ps =>
      have mem := replies_cover ok hr src
      simp only [replaceHead,src,Option.bind_eq_bind,Option.bind_some] at h
      repeat' split at h
      all_goals cases h
      all_goals first | exact single_cover hr | exact add_covers hr (subset_member (by assumption) mem)

end Gold

namespace Gold

variable {f : Facts} {b : Board}

theorem cover_append {g h : Group} :
    Covers b (g ++ h) ↔ Covers b g ∨ Covers b h := by
  simp only [Covers, List.mem_append, or_and_right, exists_or]

theorem cover_cons {r : Row} {g : Group} :
    Covers b (r::g) ↔ Holds b r ∨ Covers b g := by
  simp [Covers, or_and_right, exists_or]

theorem cover_reverse {g : Group} : Covers b g.reverse ↔ Covers b g := by
  simp [Covers]

structure Work where
  todo : Group
  saved : Group := []
  deriving Repr, Inhabited

def Work.live (b : Board) (w : Work) := Covers b w.todo ∨ Covers b w.saved

def advance (f : Facts) (w : Work) (a : Action) : Option Work :=
  match w.todo with
  | [] => none
  | r::tail =>
    if a matches .keep then some ⟨tail,r::w.saved⟩
    else (replaceHead f r a).map fun more => ⟨more ++ tail,w.saved⟩

theorem advance_sound (ok : Real f b) {w v : Work} {a : Action}
    (hw : Work.live b w) (step : advance f w a = some v) : Work.live b v := by
  obtain ⟨todo,saved⟩ := w
  cases todo with
  | nil => simp [advance] at step
  | cons r tail =>
    simp only [Work.live, cover_cons] at hw
    simp only [advance] at step
    split at step
    · cases step
      simp only [Work.live, cover_cons]
      exact hw.elim (fun h => h.elim (fun u => .inr (.inl u)) Or.inl) (fun h => .inr (.inr h))
    · cases ans : replaceHead f r a with
      | none => simp [ans] at step
      | some next =>
        simp only [ans,Option.map_some] at step
        cases step
        simp only [Work.live,cover_append]
        exact hw.imp_left (fun h => h.imp_left (fun u => replacement_sound ok u ans))

def start (f : Facts) (x : Seat) : Work := ⟨addClaims [] x (f.menu x),[]⟩

def execute (f : Facts) (w : Work) : List Action → Option Work
  | [] => some w
  | a::as => (advance f w a).bind fun v => execute f v as

theorem execute_sound (ok : Real f b) {w v : Work} {as : List Action}
    (hw : Work.live b w) (run : execute f w as = some v) : Work.live b v := by
  induction as generalizing w with
  | nil => cases run; exact hw
  | cons a as ih =>
    cases step : advance f w a with
    | none => simp [execute,step] at run
    | some u =>
      apply ih (advance_sound ok hw step)
      simpa [execute,step] using run

/-- A trace may not drop even the last unprocessed alternative.
    The output must equal the actual row sequence recorded at the boundary. -/
def certify (f : Facts) (x : Seat) (as : List Action) (rows : Group) : Bool :=
  match execute f (start f x) as with
  | none => false
  | some v => decide (v.todo = [] ∧ v.saved.reverse = rows)

theorem certify_sound (ok : Real f b) {x : Seat} {as : List Action} {rows : Group}
    (accepted : certify f x as rows = true) : Covers b rows := by
  have live : Work.live b (start f x) :=
    .inl (add_covers (by simp [Holds]) (ok.present x))
  cases run : execute f (start f x) as with
  | none => simp [certify,run] at accepted
  | some v =>
    simp only [certify,run,decide_eq_true_eq] at accepted
    rcases execute_sound ok live run with h | h
    · simp [Covers, accepted.1] at h
    · rw [← accepted.2]
      exact cover_reverse.mpr h

-- The fast32 cross-stock test conservatively allows a collision if
-- the other row mentions the same seat. This may retain extra rows.
def coexist (r s : Row) : Bool :=
  r.all fun v => s.any (fun w => w.1 == v.1) ||
                 s.all (fun w => decide (tile w.2 ≠ tile v.2))

def supported (gs : List Group) (r : Row) :=
  gs.all fun g => g.any (coexist r)

def screen (gs : List Group) := gs.map (fun g => g.filter (supported gs))

theorem coexist_sound (ok : Real f b) {r s : Row} (hr : Holds b r) (hs : Holds b s) :
    coexist r s = true := by
  apply List.all_eq_true.mpr
  intro v hv
  apply Bool.or_eq_true_iff.mpr
  by_cases same : ∃ w ∈ s, w.1 = v.1
  · obtain ⟨w, hw, eq⟩ := same
    exact .inl (List.any_eq_true.mpr ⟨w,hw,by simp [eq]⟩)
  · right
    refine List.all_eq_true.mpr fun w hw => decide_eq_true ?_
    intro eq
    exact same ⟨w,hw,ok.unique w.1 v.1 (by rw [hs w hw, hr v hv, eq])⟩

theorem screen_sound (ok : Real f b) {gs : List Group} (all : AllCovered b gs) :
    AllCovered b (screen gs) := by
  intro g hg
  obtain ⟨old, mem, rfl⟩ := List.mem_map.mp hg
  obtain ⟨r, member, hr⟩ := all old mem
  refine ⟨r,List.mem_filter.mpr ⟨member,List.all_eq_true.mpr ?_⟩,hr⟩
  intro other h
  obtain ⟨s, m, hs⟩ := all other h
  exact List.any_eq_true.mpr ⟨s,m,coexist_sound ok hr hs⟩

def permits (g : Group) (x : Seat) (p : Pose) :=
  g.any fun r => r.all fun v => decide (v.1 = x → v.2 = p)

theorem permits_sound {g : Group} (h : Covers b g) (x : Seat) :
    permits g x (b x) = true := by
  obtain ⟨r,m,actual⟩ := h
  refine List.any_eq_true.mpr ⟨r,m,List.all_eq_true.mpr ?_⟩
  intro v hv
  apply decide_eq_true
  intro eq
  rw [← eq]
  exact (actual v hv).symm

structure Certificate where
  pivot : Seat
  actions : List Action
  rows : Group

def checkGroups (f : Facts) (cs : List Certificate) :=
  cs.all fun c => certify f c.pivot c.actions c.rows

theorem groups_sound (ok : Real f b) {cs : List Certificate} (h : checkGroups f cs = true) :
    AllCovered b (screen (cs.map Certificate.rows)) := by
  apply screen_sound ok
  intro g hg
  obtain ⟨c,m,rfl⟩ := List.mem_map.mp hg
  exact certify_sound ok (List.all_eq_true.mp h c m)

/-- No other group can rule out the actual pose of a completion. -/
theorem deletion_sound (ok : Real f b) {cs : List Certificate} (h : checkGroups f cs = true)
    {g : Group} (included : g ∈ screen (cs.map Certificate.rows))
    {x : Seat} {p : Pose} (removed : permits g x p = false) : b x ≠ p := by
  intro e
  rw [← e,permits_sound (groups_sound ok h g included)] at removed
  contradiction

theorem rejection_sound {cs : List Certificate} (h : checkGroups f cs = true)
    (empty : [] ∈ screen (cs.map Certificate.rows)) : ¬ Real f b := by
  intro ok
  have impossible := groups_sound ok h [] empty
  simp [Covers] at impossible

#print axioms deletion_sound
#print axioms rejection_sound
end Gold
