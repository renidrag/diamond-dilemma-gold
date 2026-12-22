import Gold.Proof

/- A lane names one possible row, not one physical piece. A ticket
   records the rows that still support one pose. Use arbitrary-precision
   sets of bits and list quantifiers, not the worker's carry/borrow or
   grouped word operations. The invariant follows *all* true rows. -/
namespace Gold

abbrev Lane := Nat × Row
abbrev Block := List Lane
abbrev Blocks := List Block
abbrev Link := Seat → Pose → Seat → Pose → Bool

def bodies (gs : Blocks) := gs.map fun g => g.map Prod.snd
def TrueAt (b : Board) (gs : Blocks) (i : Nat) :=
  ∃ r, (i,r) ∈ gs.flatten ∧ Holds b r
def Complete (b : Board) (gs : Blocks) (bits : Nat) :=
  ∀ i, TrueAt b gs i → bits.testBit i = true

def combine {α : Type} (xs : List α) (fn : α → Nat) : Nat :=
  xs.foldr (fun x v => fn x ||| v) 0

theorem combine_bit {α : Type} {xs : List α} {fn : α → Nat} {i : Nat} :
    (combine xs fn).testBit i = true ↔ ∃ v ∈ xs, (fn v).testBit i = true := by
  induction xs with
  | nil => simp [combine]
  | cons a tail ih =>
    change (fn a ||| combine tail fn).testBit i = true ↔ _
    simp only [Nat.testBit_or, Bool.or_eq_true, ih, List.mem_cons, or_and_right, exists_or]
    simp

def without (a b : Nat) := a ^^^ (a &&& b)
theorem without_bit (a b i : Nat) :
    (without a b).testBit i = true ↔ a.testBit i = true ∧ b.testBit i = false := by
  simp only [without, Nat.testBit_xor, Nat.testBit_and]
  cases a.testBit i <;> cases b.testBit i <;> decide

def maskOf (g : Block) := combine g fun v => 2^v.1
def backed (gs : Blocks) (bits : Nat) :=
  gs.all fun g => g.any fun v => bits.testBit v.1

def permitted (r : Row) (x : Seat) (p : Pose) : Bool :=
  if r.any (fun v => v.1 == x) then r.any (fun v => v.2 == p)
  else r.all (fun v => decide (tile v.2 ≠ tile p))

structure Ticket where
  pose : Pose
  bits : Nat
  deriving Inhabited, Repr
abbrev Offers := List Ticket

structure Charge where
  owner : Seat
  label : Nat
  bits : Nat
  deriving Inhabited
abbrev Ledger := List Charge

-- A label can be forced even if its orientation is ambiguous.
def forced (ts : Offers) (t : Ticket) :=
  without t.bits (combine ts fun q => if tile q.pose ≠ tile t.pose then q.bits else 0)

def charges (x : Seat) (ts : Offers) : Ledger :=
  (ts.map fun t => (⟨x,tile t.pose,forced ts t⟩ : Charge)).filter (fun c => c.bits != 0)

def blocked (reg : Ledger) (x : Seat) (p : Pose) :=
  combine reg fun c => if c.owner ≠ x ∧ c.label = tile p then c.bits else 0

structure Sheet where
  live : Nat
  atSeat : Seat → Offers
  bills : Ledger := []

def initial (f : Facts) (gs : Blocks) : Sheet :=
  let bits := maskOf gs.flatten
  ⟨bits, fun x => (f.menu x).map fun p => ⟨p,bits⟩, []⟩

def Sheet.update (s : Sheet) (x : Seat) (ts : Offers) : Sheet :=
  {s with atSeat := fun y => if y = x then ts else s.atSeat y}

def activeRows (g : Block) (live : Nat) :=
  (g.filter fun v => live.testBit v.1).map Prod.snd

def seatMask (gs : Blocks) (x : Seat) (p : Pose) :=
  maskOf (gs.flatten.filter fun v => permitted v.2 x p)

def meeting (edge : Link) (s : Sheet) (x : Seat) (p : Pose) : List Seat → Nat → Nat
  | [],bits => bits
  | y::ys,bits =>
    let candidates := combine (s.atSeat y) fun t => if edge x p y t.pose then t.bits else 0
    meeting edge s x p ys (bits &&& candidates)

def refineTickets (gs : Blocks) (edge : Link) (s : Sheet) (x : Seat)
    (ys : List Seat) (first : Bool) : Offers :=
  ((s.atSeat x).map fun t =>
    let prior := if first then seatMask gs x t.pose else t.bits
    let bits := without (prior &&& s.live) (blocked s.bills x t.pose)
    (⟨t.pose,meeting edge s x t.pose ys bits⟩ : Ticket)).filter fun t => backed gs t.bits

inductive Op where
  | project (g : Block) (x : Seat)
  | visit (x : Seat) (ys : List Seat) (first bill : Bool)
  | reset
  deriving Inhabited

-- The proof works for any order, with arbitrary subsets of neighbours.
-- The trace reader also checks the exact ordering used in fast32.
def move (gs : Blocks) (edge : Link) (s : Sheet) : Op → Sheet
  | .project g x =>
    if g ∈ gs then
      let kept := activeRows g s.live
      s.update x ((s.atSeat x).filter fun t => permits kept x t.pose)
    else s
  | .visit x ys first bill =>
    let ts := refineTickets gs edge s x ys first
    {s.update x ts with
      live := combine ts Ticket.bits
      bills := if bill then charges x ts ++ s.bills else s.bills}
  | .reset => {s with bills := []}

def GoodAt (b : Board) (gs : Blocks) (x : Seat) (ts : Offers) :=
  ∃ t ∈ ts, t.pose = b x ∧ Complete b gs t.bits

def Settled (b : Board) (gs : Blocks) (reg : Ledger) :=
  ∀ c ∈ reg, ∀ i, TrueAt b gs i → c.bits.testBit i = true → c.label = tile (b c.owner)

structure Safe (b : Board) (gs : Blocks) (s : Sheet) : Prop where
  live : Complete b gs s.live
  tickets : ∀ x, GoodAt b gs x (s.atSeat x)
  costs : Settled b gs s.bills

variable {gs : Blocks} {f : Facts} {b : Board} {s : Sheet} {edge : Link}

theorem mask_bit {i : Nat} {r : Row} {g : Block} (h : (i,r) ∈ g) :
    (maskOf g).testBit i = true :=
  combine_bit.mpr ⟨(i,r),h,by simp⟩

theorem initial_safe (ok : Real f b) : Safe b gs (initial f gs) := by
  have enough : Complete b gs (maskOf gs.flatten) := by
    rintro i ⟨r,h,_⟩
    exact mask_bit h
  refine ⟨enough,fun x => ?_,by simp [Settled, initial]⟩
  exact ⟨⟨b x,_⟩,List.mem_map.mpr ⟨b x,ok.present x,rfl⟩,rfl,enough⟩

theorem permitted_actual (ok : Real f b) {r : Row} (hr : Holds b r) (x : Seat) :
    permitted r x (b x) = true := by
  unfold permitted
  split
  · rename_i has
    obtain ⟨v, hv, eq⟩ := List.any_eq_true.mp has
    have h : v.1 = x := by simpa using eq
    exact List.any_eq_true.mpr ⟨v,hv,by simp [← hr v hv,h]⟩
  · rename_i none
    apply List.all_eq_true.mpr
    intro v hv
    apply decide_eq_true
    intro bad
    have eq := ok.unique v.1 x (by rw [hr v hv,bad])
    exact none (List.any_eq_true.mpr ⟨v,hv,by simp [eq]⟩)

theorem seat_complete (ok : Real f b) (x : Seat) :
    Complete b gs (seatMask gs x (b x)) := by
  rintro i ⟨r,h,held⟩
  exact mask_bit (List.mem_filter.mpr ⟨h,permitted_actual ok held x⟩)

theorem choose_true (all : AllCovered b (bodies gs)) {g : Block} (h : g ∈ gs) :
    ∃ i r, (i,r) ∈ g ∧ Holds b r := by
  obtain ⟨r,m,held⟩ := all _ (List.mem_map.mpr ⟨g,h,rfl⟩)
  obtain ⟨⟨i,u⟩,h',rfl⟩ := List.mem_map.mp m
  exact ⟨i,u,h',held⟩

theorem backed_true (all : AllCovered b (bodies gs)) {bits : Nat}
    (full : Complete b gs bits) : backed gs bits = true := by
  apply List.all_eq_true.mpr
  intro g h
  obtain ⟨i,r,m,held⟩ := choose_true all h
  exact List.any_eq_true.mpr ⟨(i,r),m,full i ⟨r,List.mem_flatten.mpr ⟨g,h,m⟩,held⟩⟩

theorem active_sound (all : AllCovered b (bodies gs)) (safe : Safe b gs s)
    {g : Block} (h : g ∈ gs) : Covers b (activeRows g s.live) := by
  obtain ⟨i,r,m,held⟩ := choose_true all h
  have kept := safe.live i ⟨r,List.mem_flatten.mpr ⟨g,h,m⟩,held⟩
  exact ⟨r,List.mem_map.mpr ⟨(i,r),List.mem_filter.mpr ⟨m,kept⟩,rfl⟩,held⟩

theorem charges_sound {x : Seat} {ts : Offers} (good : GoodAt b gs x ts) :
    Settled b gs (charges x ts) := by
  obtain ⟨a,mem,eq,support⟩ := good
  intro c h i hi paid
  obtain ⟨t,_,rfl⟩ := List.mem_map.mp (List.mem_filter.mp h).1
  change tile t.pose = tile (b x)
  apply Classical.byContradiction
  intro bad
  have diff : tile a.pose ≠ tile t.pose := by rw [eq]; exact Ne.symm bad
  have other := (without_bit _ _ _).mp paid |>.2
  have present : (combine ts fun q => if tile q.pose ≠ tile t.pose then q.bits else 0).testBit i = true :=
    combine_bit.mpr ⟨a,mem,by simpa [diff] using support i hi⟩
  exact Bool.false_ne_true (other.symm.trans present)

theorem unblocked (ok : Real f b) (safe : Safe b gs s) (x : Seat)
    {i : Nat} (hi : TrueAt b gs i) :
    (blocked s.bills x (b x)).testBit i = false := by
  apply Bool.eq_false_iff.mpr
  intro h
  obtain ⟨c,member,hc⟩ := combine_bit.mp h
  by_cases pay : c.owner ≠ x ∧ c.label = tile (b x)
  · have label := safe.costs c member i hi (by simpa [pay] using hc)
    exact pay.1 (ok.unique _ _ (label.symm.trans pay.2))
  · simp [pay] at hc

def Seams (edge : Link) (b : Board) := ∀ x y, edge x (b x) y (b y) = true

theorem meeting_sound (links : Seams edge b) (safe : Safe b gs s)
    (x : Seat) (ys : List Seat) {bits : Nat} (h : Complete b gs bits) :
    Complete b gs (meeting edge s x (b x) ys bits) := by
  induction ys generalizing bits with
  | nil => exact h
  | cons y ys ih =>
    apply ih
    intro i hi
    obtain ⟨t,m,pose,full⟩ := safe.tickets y
    rw [Nat.testBit_and,h i hi,Bool.true_and]
    exact combine_bit.mpr ⟨t,m,by simpa [pose,links x y] using full i hi⟩

theorem refine_sound (ok : Real f b) (links : Seams edge b)
    (all : AllCovered b (bodies gs)) (safe : Safe b gs s)
    (x : Seat) (ys : List Seat) (first : Bool) :
    GoodAt b gs x (refineTickets gs edge s x ys first) := by
  obtain ⟨⟨p,bits⟩,mem,eq,support⟩ := safe.tickets x
  change p = b x at eq
  subst p
  let prior := if first then seatMask gs x (b x) else bits
  have prev : Complete b gs prior := by
    unfold prior
    split
    · exact seat_complete ok x
    · exact support
  have valid : Complete b gs (without (prior &&& s.live) (blocked s.bills x (b x))) := by
    intro i hi
    apply (without_bit ..).mpr
    exact ⟨by rw [Nat.testBit_and,prev i hi,safe.live i hi]; rfl,unblocked ok safe x hi⟩
  have next := meeting_sound links safe x ys valid
  exact ⟨⟨b x,_⟩, List.mem_filter.mpr ⟨List.mem_map.mpr ⟨_,mem,rfl⟩,backed_true all next⟩,rfl,next⟩

theorem update_good {x : Seat} {ts : Offers} (safe : Safe b gs s) (h : GoodAt b gs x ts) :
    ∀ y, GoodAt b gs y ((s.update x ts).atSeat y) := by
  intro y
  by_cases eq : y = x
  · subst y; simpa [Sheet.update] using h
  · simpa [Sheet.update,eq] using safe.tickets y

theorem move_sound (ok : Real f b) (links : Seams edge b)
    (all : AllCovered b (bodies gs)) (safe : Safe b gs s) (op : Op) :
    Safe b gs (move gs edge s op) := by
  cases op with
  | reset => exact ⟨safe.live,safe.tickets,by simp [move,Settled]⟩
  | project g x =>
    simp only [move]
    split
    · rename_i h
      refine ⟨safe.live,update_good safe ?_,safe.costs⟩
      obtain ⟨t,mem,pose,support⟩ := safe.tickets x
      exact ⟨t,List.mem_filter.mpr ⟨mem,by rw [pose]; exact permits_sound (active_sound all safe h) x⟩,
        pose,support⟩
    · exact safe
  | visit x ys first bill =>
    have next := refine_sound ok links all safe x ys first
    refine ⟨?_,update_good safe next,?_⟩
    · obtain ⟨t,mem,_,support⟩ := next
      exact fun i hi => combine_bit.mpr ⟨t,mem,support i hi⟩
    · intro c hc
      simp only [move] at hc
      split at hc
      · rcases List.mem_append.mp hc with debt|debt
        · exact charges_sound next c debt
        · exact safe.costs c debt
      · exact safe.costs c hc

theorem steps_sound (ok : Real f b) (links : Seams edge b)
    (all : AllCovered b (bodies gs)) (safe : Safe b gs s) (steps : List Op) :
    Safe b gs (steps.foldl (move gs edge) s) := by
  induction steps generalizing s with
  | nil => exact safe
  | cons op _ ih => exact ih (move_sound ok links all safe op)

abbrev Result := Option (Seat → List Pose)

def Survives (b : Board) : Result → Prop
  | none => False
  | some out => ∀ x, b x ∈ out x

def accepts (gs : Blocks) (s : Sheet) : Result → Bool
  | none => !backed gs s.live || (List.finRange 160).any fun x => (s.atSeat x).isEmpty
  | some out => (List.finRange 160).all fun x => decide ((s.atSeat x).map Ticket.pose = out x)

-- Single executable check, including starting alternatives, sibling
-- accounting, cross-inventory pruning, projections, both passes, and
-- the actual terminal outcome. The algebra is independent of scheduling.
def verify (f : Facts) (edge : Link) (cs : List Certificate) (gs : Blocks)
    (ops : List Op) (out : Result) : Bool :=
  checkGroups f cs && decide (bodies gs = screen (cs.map Certificate.rows)) &&
  accepts gs (ops.foldl (move gs edge) (initial f gs)) out

theorem verify_sound {cs : List Certificate} {ops : List Op} {out : Result}
    (ok : Real f b) (links : Seams edge b) (accepted : verify f edge cs gs ops out = true) :
    Survives b out := by
  simp only [verify, Bool.and_eq_true,decide_eq_true_eq] at accepted
  obtain ⟨⟨checked,equal⟩,last⟩ := accepted
  have all : AllCovered b (bodies gs) := equal.symm ▸ groups_sound ok checked
  have good := steps_sound ok links all (initial_safe ok) ops
  cases out with
  | none =>
    simp only [accepts,backed_true all good.live,Bool.not_true,Bool.false_or,List.any_eq_true] at last
    obtain ⟨x,_,empty⟩ := last
    obtain ⟨t,h,_⟩ := good.tickets x
    simp [List.isEmpty_iff.mp empty] at h
  | some out =>
    intro x
    have exactOutput := of_decide_eq_true (List.all_eq_true.mp last x (List.mem_finRange x))
    obtain ⟨t,mem,pose,_⟩ := good.tickets x
    rw [← exactOutput]
    exact List.mem_map.mpr ⟨t,mem,pose⟩

#print axioms verify_sound
end Gold
