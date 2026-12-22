import Gold.Physics
import Std.Data.HashMap

namespace Gold

structure Line where
  tag : String
  fields : List Nat
  deriving Inhabited, Repr

abbrev Stats := Std.HashMap String Nat

structure Cursor where
  lines : Array Line
  i : Nat := 0
  tree : Array Line := #[]
  j : Nat := 0
  stats : Stats := {}
  deriving Inhabited

abbrev Audit := StateT Cursor (Except String)

def failAt {α : Type} (msg : String) : Audit α := do
  let s ← get
  throw s!"record {s.i}, {msg}"

def ensure (condition : Bool) (msg : String) : Audit Unit :=
  if condition then pure () else failAt msg

def count (key : String) (n := 1) : Audit Unit := do
  modify fun s => {s with stats := s.stats.insert key (s.stats.getD key 0 + n)}

def peek : Audit String := do
  let s ← get
  return (s.lines[s.i]?.map Line.tag).getD ""

def read (key : String) : Audit (List Nat) := do
  let s ← get
  let some v := s.lines[s.i]? | failAt s!"expected {key} before end"
  if v.tag != key then failAt s!"expected {key}, got {v.tag}"
  set {s with i := s.i+1}
  return v.fields

def seat (x : Nat) : Audit Seat :=
  if h : x < 160 then pure ⟨x,h⟩ else failAt "cell out of range"

def decode (text : String) : Except String (Array Line) := do
  let mut lines := #[]
  for line in text.splitOn "\n" do
    if line.isEmpty then continue
    let key::args := line.splitOn " " | throw "blank record"
    let some values := args.mapM String.toNat? | throw s!"non-numeric field at {lines.size+1}"
    lines := lines.push ⟨key,values⟩
  return lines

def bitCount (w : Nat) : Nat := Id.run do
  let mut n := 0
  let mut v := w
  for _ in [:64] do
    if v == 0 then break
    v := v &&& (v-1)
    n := n+1
  return n

def size (bits : Bits) := bits.foldl (fun n v => n+bitCount v) 0

def readSnapshot (serial : Nat) : Audit Snapshot := do
  ensure ((← read "I") == [serial]) "missing snapshot"
  let mut fixed := #[]
  let mut dom := #[]
  let mut used := []
  for x in allSeats do
    let data ← read "M"
    match data with
    | 0::n::bits =>
      ensure (bits.length == 15 && bits.all (· < 2^64) && size bits.toArray == n && n > 0)
         "invalid initial domain"
      let allowed := if hand x == 0 then 0x5555555555555555 else 0xaaaaaaaaaaaaaaaa
      ensure (bits.all fun w => (w &&& allowed) == w) "wrong-hand pose"
      fixed := fixed.push none
      dom := dom.push bits.toArray
    | [k] =>
      let p := k-1
      ensure (k != 0 && p < 960 && p%2 == hand x && !(used.contains (tile p))) "bad fixed pose"
      used := tile p :: used
      fixed := fixed.push (some p)
      dom := dom.push (basis p)
    | _ => failAt "domain record"
  let mut spent := Array.replicate 15 0
  for k in used do
    for p in [6*k:6*k+6] do spent := spent.modify (p/64) (· ||| (1 <<< (p%64)))
  for x in allSeats do
    if fixed[x.val]!.isSome then continue
    for j in [:15] do
      ensure (spent[j]! &&& dom[x.val]![j]! == 0) "fixed piece still available"
  count "snapshots"
  return ⟨fixed,dom,used.length⟩

def stockWords (r : Row) : List Nat := Id.run do
  let mut words := #[0,0,0]
  for (_,p) in r do
    let k := tile p
    words := words.modify (k/64) (· ||| (1 <<< (k%64)))
  return words.toList

def checkWords (r : Row) (words : List Nat) : Audit Unit := do
  if stockWords r != words then failAt "provisional inventory differs"
  count "stock_checks"

def parseRows (n : Nat) (fields : List Nat) : Audit Group := do
  let mut input := fields
  let mut rs := []
  for _ in [:n] do
    let len::rest := input | failAt "missing row"
    ensure (0 < len && len ≤ 20) "row length"
    input := rest
    let mut row := []
    for _ in [:len] do
      let x::p::tail := input | failAt "truncated row"
      ensure (p < 960) "pose out of range"
      row := ((← seat x),p)::row
      input := tail
    rs := row::rs
  ensure input.isEmpty "extra row data"
  return rs.reverse

structure Script where
  work : Work
  actions : Array Action := #[]
  deriving Inhabited

def applyStep (f : Facts) (s : Script) (a : Action) : Audit Script := do
  let some v := advance f s.work a | do
    let r := s.work.todo.headD []
    match a with
    | .ask y z .. | .fork y z .. =>
      failAt s!"unjustified {repr a}, reconstructed {repr (replies f r y z)}, row {repr r}"
    | _ => failAt s!"unjustified {repr a}, row {repr r}"
  return ⟨v, s.actions.push a⟩

structure Fork where
  y : Seat
  z : Seat
  p : Pose
  q : Pose
  deriving Repr, Inhabited

-- A single extend_row. An exact pair at cap three is deferred. Later
-- forced moves may occupy its seat or spend one of its candidate pieces.
def leg (f : Facts) (s : Script) (room : Bool) : Audit (Script × Option Fork) := do
  let mut state := s
  let mut saved : Option Fork := none
  for _ in [:61] do
    let r::_ := state.work.todo | failAt "no open row"
    let tag ← peek
    let data ← read tag
    match tag,data with
    | "Q",y::z::cap::n::payload =>
      let y ← seat y
      let z ← seat z
      ensure (cap == (if room && saved.isNone then 3 else 2) && n ≤ cap && r.length < 20)
        "invalid count or reply cap"
      let offers := payload.take n
      checkWords r (payload.drop n)
      state ← applyStep f state (.ask y z cap offers)
      count "questions"
      if n == 0 then
        count "empty_menus"
        return (state,none)
      if n == 1 then count "forced"
      if n == cap then count "saturated"
      if n == 2 && cap == 3 then
        saved := some ⟨y,z,offers[0]!,offers[1]!⟩
        count "deferred"
    | "K",[] =>
      if let some fork := saved then
        if r.length < 20 && (claimed r fork.z).isNone then return (state,saved)
        count "cancelled"
      return (← applyStep f state .keep,none)
    | "C",[x,y] =>
      count "seam_failures"
      return (← applyStep f state (.cut (.seam (← seat x) (← seat y))),none)
    | "S",[] =>
      count "star_failures"
      return (← applyStep f state (.cut .star),none)
    | "L",[] =>
      count "loop_failures"
      return (← applyStep f state (.cut .loop),none)
    | _,_ => failAt s!"unexpected {tag} in leg"
  failAt "too many contacts in one row"

def candidate (f : Facts) (s : Script) (p room : Nat) : Audit (Script × Group) := do
  ensure ((← read "A") == [p,room]) "wrong starting alternative or capacity"
  count "anchors"
  if room == 1 then count "no_split_space"
  let before := s.work.saved.length
  let (prior,deferred) ← leg f s (room > 1)
  let mut state := prior
  if let some fork := deferred then
    let z::a::b::words ← read "F" | failAt "invalid split"
    ensure (fork.z.val == z && fork.p == a && fork.q == b && a != b) "fork differs from the exact pair"
    let r::_ := prior.work.todo | failAt "no parent"
    checkWords r words
    state ← applyStep f prior (.fork fork.y fork.z [a,b])
    count "forks"
    for q in [a,b] do
      let child::_ := state.work.todo | failAt "missing child"
      ensure (child == (fork.z,q)::r) "sibling contamination"
      if r.any (fun v => tile v.2 == tile q) then
        ensure ((← read "U") == [q]) "wrong spent reply"
        state ← applyStep f state .spent
        count "spent_children"
      else
        let (childState,none) ← leg f state false | failAt "nested split"
        state := childState
  let n::raw ← read "R" | failAt "missing child summary"
  ensure (n ≤ 2 && n ≤ room && state.work.saved.length == before + n) "alternative count"
  let rows ← parseRows n raw
  ensure (rows == (state.work.saved.take n).reverse) "recorded alternatives differ"
  count "retained_rows" n
  if n == 0 then count "rejected_anchors"
  return (state,rows)

def groupAt (f : Facts) (x : Seat) (offset : Nat) : Audit Certificate := do
  ensure ((← read "G") == [x.val]) "group order"
  let poses := f.menu x
  let mut room := 64-offset-poses.length
  let mut state : Script := { work := start f x }
  let mut rows := []
  for p in poses do
    let (next,kept) ← candidate f state p room
    state := next
    rows := rows ++ kept
    room := room + 1 - kept.length
  count "groups"
  return ⟨x,state.actions.toList,rows⟩

def readGroups (f : Facts) (m : Snapshot) : Audit (List Certificate) := do
  let mut offset := 0
  let mut cs := []
  for x in allSeats do
    if m.fixed[x.val]!.isSome then continue
    let n := size m.dom[x.val]!
    if n > 6 || offset+n ≥ 64 then continue
    let c ← groupAt f x offset
    cs := c::cs
    if c.rows.isEmpty then break
    offset := offset+c.rows.length+1
    ensure (offset ≤ 64) "row overflow"
  unless checkGroups f cs do failAt "group proof failed"
  return cs.reverse

end Gold
