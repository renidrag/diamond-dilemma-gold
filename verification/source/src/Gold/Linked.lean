import Gold.StreamProof

/- A row is checked once. Its placements must equal the next pending path
   reconstructed from the independent root, ordered exits and previous splits.
   Only the membership test for a single decision ignores the order of choices.
   The traversal always uses the original order. -/
namespace Gold.Linked
open Compact

variable {d : Catalogue}

def flipped (q : Query) : Query := ⟨q.seat, q.kept.reverse⟩

private theorem same_permits (q : Query) : Compact.permits (flipped q) = Compact.permits q := by
  funext v
  simp [Compact.permits, flipped]

private theorem same_extend (d : Catalogue) (q : Query) (r : Row) :
    Compact.extend d (flipped q) r = Compact.extend d q r := by
  funext s
  simp only [Compact.extend, same_permits]

private theorem same_visit (d : Catalogue) (q : Query) (data : ByteArray) (fuel : Nat) :
    Compact.visit d (flipped q) data fuel = Compact.visit d q data fuel := by
  induction fuel with
  | zero => funext r k; rfl
  | succ n ih =>
    funext r k
    simp only [Compact.visit, ih, Compact.expand, same_extend]

-- This includes rejected certificates, not just those representing real boards.
theorem reversed_menu (a : StreamCheck.Reader d) (r : Row) (q : Query) (data : ByteArray) :
    StreamCheck.accept a r (flipped q) data = StreamCheck.accept a r q data := by
  rw [StreamCheck.accept_eq, Indexed.accept_eq]
  simp only [Compact.accept, same_visit]

structure Claim where
  path : Row
  query : Query
  data : ByteArray

structure Cursor where
  todo : Group
  exits : Group
  deriving DecidableEq, Inhabited

def beginJob (root : Row) (exits : Group) : Cursor := ⟨[root], exits⟩

-- An export is mandatory exactly when the head is the next expected exit.
-- A later exit can never be selected in its place.
def expose : Group → Group → Cursor
  | r::rs, x::xs => if r = x then expose rs xs else ⟨r::rs, x::xs⟩
  | rs, xs => ⟨rs, xs⟩

def advance (s : Cursor) (q : Query) : Cursor :=
  match s.todo with
  | [] => s
  | r::rs => ⟨children r q ++ rs, s.exits⟩

def finish (s : Cursor) : Bool :=
  let w := expose s.todo s.exits
  w.todo.isEmpty && w.exits.isEmpty

-- The executor supplies a claim parsed from the actual row and proof streams.
-- Neither the block planner nor the certificate generator can certify a split.
def step (a : StreamCheck.Reader d) (s : Cursor) (c : Claim) : Option Cursor :=
  let w := expose s.todo s.exits
  match w.todo with
  | [] => none
  | r::_ =>
    if decide (r = c.path) && LocalTree.vacant r c.query.seat &&
        decide c.query.kept.Nodup && StreamCheck.accept a r c.query c.data
    then some (advance w c.query) else none

def walk (a : StreamCheck.Reader d) : List Claim → Cursor → Option Cursor
  | [],s => some s
  | c::cs,s => (step a s c).bind (walk a cs)

def pass (a : StreamCheck.Reader d) (s : Cursor) (cs : List Claim) : Bool :=
  match walk a cs s with
  | some t => finish t
  | none => false

-- Specification of the earlier path linker and the two acceptance tests.
-- Their proof data and placement order are those of the same decoded claims.
def paths : List Claim → Cursor → Bool
  | [],s => finish s
  | c::cs,s =>
    let w := expose s.todo s.exits
    match w.todo with
    | [] => false
    | r::_ => decide (r = c.path) && paths cs (advance w c.query)

def strict (a : StreamCheck.Reader d) (c : Claim) : Bool :=
  StreamCheck.accept a c.path (flipped c.query) c.data

def exports : Group → Group → List Event → List Event
  | r::rs,x::xs,es => if r = x then .emit :: exports rs xs es else es
  | _,_,es => es

def tape : List Claim → Cursor → List Event
  | [],s => exports s.todo s.exits []
  | c::cs,s =>
    let w := expose s.todo s.exits
    exports s.todo s.exits (.split c.query c.data :: tape cs (advance w c.query))

theorem run_exports (a : StreamCheck.Reader d) (rs xs : Group) (es : List Event) :
    StreamCheck.run a (exports rs xs es) rs xs =
      StreamCheck.run a es (expose rs xs).todo (expose rs xs).exits := by
  induction rs generalizing xs with
  | nil => rfl
  | cons r rs ih =>
    cases xs with
    | nil => rfl
    | cons x xs =>
      by_cases h : r = x
      · simp [exports, expose, h, StreamCheck.run, ih]
      · simp [exports, expose, h]

theorem pass_cons (a : StreamCheck.Reader d) (c : Claim) (cs : List Claim) (s : Cursor) :
    pass a s (c::cs) =
      match step a s c with
      | none => false
      | some t => pass a t cs := by
  cases h : step a s c <;> simp [pass, walk, h]

theorem pass_eq (a : StreamCheck.Reader d) (cs : List Claim) (s : Cursor) :
    pass a s cs = (paths cs s && cs.all (strict a) &&
      StreamCheck.run a (tape cs s) s.todo s.exits) := by
  induction cs generalizing s with
  | nil =>
    simp only [pass, walk, finish, paths, tape, run_exports, StreamCheck.run, List.all_nil]
    simp
  | cons c cs ih =>
    rw [pass_cons, tape, run_exports]
    simp only [step, paths, List.all_cons, strict, reversed_menu]
    cases expose s.todo s.exits with
    | mk todo out =>
      cases todo with
      | nil => rfl
      | cons r rs =>
        by_cases hr : r = c.path
        · subst r
          cases hv : LocalTree.vacant c.path c.query.seat <;>
            cases hn : decide c.query.kept.Nodup <;>
            cases hc : StreamCheck.accept a c.path c.query c.data <;>
            simp [StreamCheck.run, hv, hn, hc, ih, advance]
        · simp [hr]

-- The planner sees just the ordered queries. It makes no truth judgement.
def predict (s : Cursor) (q : Query) :=
  advance (expose s.todo s.exits) q

def forecast : List Claim → Cursor → Cursor
  | [], s => s
  | c::cs, s => forecast cs (predict s c.query)

theorem step_predict (a : StreamCheck.Reader d) (s t : Cursor) (c : Claim)
    (h : step a s c = some t) : t = predict s c.query := by
  simp only [step] at h
  split at h
  · contradiction
  · split at h
    · exact (Option.some.inj h).symm
    · contradiction

theorem cursor_unique (a : StreamCheck.Reader d) (cs : List Claim) (s t : Cursor)
    (h : walk a cs s = some t) : t = forecast cs s := by
  induction cs generalizing s with
  | nil => exact (Option.some.inj h).symm
  | cons c cs ih =>
    rw [walk] at h
    cases he : step a s c with
    | none => simp [he] at h
    | some v =>
      rw [forecast, ← step_predict a s v c he]
      apply ih
      simpa [he] using h

theorem walk_append (a : StreamCheck.Reader d) (xs ys : List Claim) (s : Cursor) :
    walk a (xs ++ ys) s = (walk a xs s).bind (walk a ys) := by
  induction xs generalizing s with
  | nil => rfl
  | cons c cs ih =>
    cases h : step a s c <;> simp [walk,h,ih]

-- For any partition, including cuts immediately before or after an export,
-- compare each computed boundary to the one expected by the next block.
def blocks (a : StreamCheck.Reader d) : List (List Claim) → Cursor → Bool
  | [], s => finish s
  | cs::rest, s =>
    let t := forecast cs s
    decide (walk a cs s = some t) && blocks a rest t

theorem blocks_eq (a : StreamCheck.Reader d) (parts : List (List Claim)) (s : Cursor) :
    blocks a parts s = pass a s parts.flatten := by
  induction parts generalizing s with
  | nil => rfl
  | cons cs rest ih =>
    simp only [blocks, List.flatten_cons, ih, pass, walk_append]
    cases h : walk a cs s with
    | none => simp
    | some t =>
      rw [cursor_unique a cs s t h]
      simp

theorem both_eq (a : StreamCheck.Reader d) (parts : List (List Claim)) (s : Cursor) :
    blocks a parts s = (paths parts.flatten s && parts.flatten.all (strict a) &&
      StreamCheck.run a (tape parts.flatten s) s.todo s.exits) :=
  (blocks_eq a parts s).trans (pass_eq a parts.flatten s)

variable {b : Board} {gs : List Transport.Map} {layers : List Recovery.Layer}

theorem checked_job (a : StreamCheck.Reader d) (answer : Line.Answer d b)
    (audit : Ground.audit d gs layers = true)
    {r : Row} {xs : Group} {parts : List (List Claim)} (hr : Holds b r)
    (yes : blocks a parts (beginJob r xs) = true) : Covers b xs := by
  rw [both_eq] at yes
  exact StreamCheck.checked_job a answer audit hr (Bool.and_eq_true _ _ |>.mp yes).2

theorem checked_closed (a : StreamCheck.Reader d) (answer : Line.Answer d b)
    (audit : Ground.audit d gs layers = true)
    {r : Row} {parts : List (List Claim)}
    (yes : blocks a parts (beginJob r []) = true) : ¬ Holds b r := by
  rw [both_eq] at yes
  exact StreamCheck.checked_closed a answer audit (Bool.and_eq_true _ _ |>.mp yes).2

#print axioms reversed_menu
#print axioms pass_eq
#print axioms cursor_unique
#print axioms blocks_eq
#print axioms both_eq
#print axioms checked_job
#print axioms checked_closed
end Gold.Linked
