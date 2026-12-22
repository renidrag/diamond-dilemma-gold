import Gold.Trace
import Gold.Laws
import Gold.Witness

namespace Gold

-- Physical seam occupancy directly from the paired digits. This is a
-- weaker predicate than the screened mate list used by contact.
def slotCodes (d : Catalogue) : Array (Nat × Nat) :=
  (Array.range 480).map fun e => Id.run do
    let mut left := 0
    let mut right := 0
    for k in [:11] do
      if d.wiring[e/3]![11*(e%3)+k]! != 33 then
        left := left + 2^k
        right := right + 2^(10-k)
    return (left,right)

-- A two-piece loop would stay on the common seam. Walk from each
-- occupied slot, stopping as soon as either end leaves that seam.
def sealedPair (d : Catalogue) (a b : Nat) : Bool := Id.run do
  let aa := d.wiring[a/3]!
  let bb := d.wiring[b/3]!
  for i in [:11] do
    if aa[11*(a%3)+i]! == 33 then continue
    let mut k := i
    for _ in [:11] do
      let v := bb[11*(b%3)+10-k]!
      if v/11 != b%3 then break
      let w := aa[11*(a%3)+10-v%11]!
      if w/11 != a%3 then break
      k := w%11
      if i == k then return true
  return false

def unlink (allowed : Array (Array Nat)) (a b : Nat) : Array (Array Nat) :=
  (allowed.modify a (fun v => v.filter (· != b))).modify b (fun v => v.filter (· != a))

-- Recompute the engine's physical contact list. Raw synthetic star tables
-- retain ranks from before mandatory contacts were resolved. A mandatory
-- seam consumes both sides, and these two cells share only one edge.
def physical (d : Catalogue) (controls : Bool) : Except String Catalogue := do
  let codes := slotCodes d
  let mut menu : Array (Array Nat) := Array.replicate 480 #[]
  for a in [:480] do
    for b in [a+1:480] do
      if a/3 == b/3 || codes[a]!.1 != codes[b]!.2 || sealedPair d a b then continue
      menu := menu.modify a (·.push b)
      menu := menu.modify b (·.push a)
  if controls && d.mates != menu then throw "raw mate ranks disagree with synthetic catalogue"
  for _ in [:481] do
    let mut progress := false
    for a in [:480] do
      if menu[a]!.isEmpty then throw "no physical mate"
      if menu[a]!.size != 1 then continue
      let b := menu[a]![0]!
      for k in menu[b]! do
        if k != a then
          menu := unlink menu b k
          progress := true
      for i in [a-a%3:a-a%3+3] do
        if i == a then continue
        for j in menu[i]! do
          if j/3 == b/3 then
            menu := unlink menu i j
            progress := true
    if !progress then
      if !controls && d.mates != menu then throw "commercial mate ranks disagree with catalogue"
      return {d with screened := menu}
  throw "mandatory contacts did not stabilise"

def linksFrom (codes : Array (Nat × Nat)) : Link :=
  fun x p y q =>
    match toward x y, toward y x with
    | some i, some j => codes[side x p i]!.1 == codes[side y q j]!.2
    | _,_ => true

def makeBits (ts : Offers) : Bits :=
  ts.foldl (fun b t => b.modify (t.pose/64) (· ||| (1 <<< (t.pose%64)))) (Array.replicate 15 0)

def cross (cs : List Certificate) : Audit Blocks := do
  let gs := cs.map Certificate.rows
  let mut active := 0
  let mut low := 0
  let mut guards := 0
  let mut dead := 0
  let mut blocks := #[]
  let mut bit := 0
  for g in gs do
    let mut block := #[]
    low := low + 2^bit
    for r in g do
      active := active + 2^bit
      if supported gs r then block := block.push (bit,r)
      else
        dead := dead + 2^bit
        count "cross_deleted_rows"
      bit := bit+1
    guards := guards + 2^bit
    bit := bit+1
    blocks := blocks.push block.toList
  if gs.any List.isEmpty then count "branch_rejections"
  else
    ensure ((← read "D") == [active,low,guards,dead]) "cross-group inventory differs"
    if blocks.any List.isEmpty then count "cross_rejections"
  return blocks.toList

structure Context where
  gs : Blocks
  edge : Link

structure Progress where
  sheet : Sheet
  steps : Array Op := #[]
  failed : Bool := false

def advanceBy (c : Context) (t : Progress) (op : Op) : Progress :=
  ⟨move c.gs c.edge t.sheet op,t.steps.push op,false⟩

def projectRows (c : Context) (t : Progress) (last : Bool) : Audit Progress := do
  let mut u := t
  for g in c.gs do
    let rows := activeRows g u.sheet.live
    let first::_ := rows | failAt "no surviving alternative for projection"
    for (x,_) in first.reverse do
      if !rows.all (fun r => (claimed r x).isSome) then continue
      let prior := (u.sheet.atSeat x).length
      u := advanceBy c u (.project g x)
      let ts := u.sheet.atSeat x
      let bits := maskOf g &&& u.sheet.live
      let expected := [bits,x.val,if ts.isEmpty then 0 else 1] ++ (makeBits ts).toList
      ensure ((← read "P") == expected) s!"projection differs at cell {x.val}"
      count "projections"
      count (if last then "post_project_deleted" else "pre_project_deleted") (prior-ts.length)
      if ts.isEmpty then
        count "projection_rejections"
        return {u with failed := true}
  return u

structure Order where
  seats : Array Seat := #[]
  parent : Array (Option Seat) := Array.replicate 160 none
  children : Array (List Seat) := Array.replicate 160 []

-- Rebuild the forest by straightforward breadth-first traversal.
def arrange (m : Snapshot) (s : Sheet) : Order := Id.run do
  let mut todo := allSeats.toArray.map fun x =>
    m.fixed[x.val]!.isNone && (s.atSeat x).length ≤ 64
  let mut cells := #[]
  let mut parent := Array.replicate 160 none
  let mut children := Array.replicate 160 []
  for x in allSeats do
    if !todo[x.val]! then continue
    todo := todo.set! x.val false
    let mut cursor := cells.size
    cells := cells.push x
    for _ in [:160] do
      if cursor ≥ cells.size then break
      let y := cells[cursor]!
      cursor := cursor+1
      for side in [:3] do
        let z := neighbour y side
        if !todo[z.val]! then continue
        todo := todo.set! z.val false
        cells := cells.push z
        parent := parent.set! z.val (some y)
        children := children.modify y.val (z :: ·)
  return ⟨cells,parent,children⟩

def propagate (m : Snapshot) (c : Context) (t : Progress) : Audit Progress := do
  let tree := arrange m t.sheet
  let expected := tree.seats.toList.flatMap fun x =>
    [x.val,((tree.parent[x.val]!).map Fin.val).getD 160]
  ensure ((← read "Y") == tree.seats.size::expected) "forest topology differs"
  let mut u := t
  for pass in [:3] do
    if pass == 1 then u := advanceBy c u .reset
    let order := if pass == 0 then tree.seats.reverse else tree.seats
    for x in order do
      let ys := if pass == 0 then tree.children[x.val]! else
                if pass == 1 then tree.parent[x.val]!.toList else []
      let before := (u.sheet.atSeat x).length
      let alive := bitCount u.sheet.live
      u := advanceBy c u (.visit x ys (pass == 0) (pass != 2))
      let ts := u.sheet.atSeat x
      let live := u.sheet.live
      count "support_rows_lost" (alive-bitCount live)
      count (["inward_deleted","outward_deleted","ledger_deleted"][pass]!) (before-ts.length)
      if pass < 2 then
        let force := combine (charges x ts) Charge.bits
        let tickets := ts.flatMap fun h => [h.pose,h.bits]
        let expected := [pass,x.val,ts.length,live,force] ++ tickets
        let actual ← read "T"
        if actual != expected then
          failAt s!"tickets differ, pass {pass} cell {x.val}, expected {repr expected}, recorded {repr actual}"
        count "tickets" ts.length
        count "reserved_lanes" (bitCount force)
      else
        ensure ((← read "V") == [x.val,live] ++ (makeBits ts).toList) s!"final ledger differs at {x.val}"
        count "ledger_checks"
      if ts.isEmpty then
        count (["inward_rejections","outward_rejections","ledger_rejections"][pass]!)
        return {u with failed := true}
  if t.sheet.live == u.sheet.live then return u
  count "reprojections"
  return ← projectRows c u true

def follow (m : Snapshot) (f : Facts) (c : Context) : Audit Progress := do
  let t : Progress := {sheet := initial f c.gs}
  if c.gs.any List.isEmpty then return {t with failed := true}
  if c.gs.isEmpty then
    count "no_groups"
    return t
  let u ← projectRows c t false
  if u.failed then return u
  propagate m c u

-- Decode the *recorded* result independently of its proposed proof.
-- Positions absent from the delta have the original domain.
def readTerminal (m : Snapshot) (f : Facts) (u : Progress) : Audit Result := do
  let mut output := allSeats.toArray.map f.menu
  let mut prior := 0
  for _ in [:160] do
    if (← peek) != "O" then break
    let x::words ← read "O" | failAt "missing changed domain"
    ensure (!u.failed && x ≥ prior && x < 160 && words.length == 15 && words.all (· < 2^64))
      "invalid domain delta"
    let bits := words.toArray
    ensure (m.fixed[x]!.isNone && bits != m.dom[x]! && size bits > 0) "invalid domain change"
    output := output.set! x (members bits)
    prior := x+1
    count "changed_domains"
    count "applied_deletions" (size m.dom[x]! - size bits)
  ensure ((← read "Z") == [if u.failed then 0 else 1]) "incorrect terminal verdict"
  if u.failed then
    count "rejections"
    return none
  count "successes"
  return some (fun x => output[x.val]!)

def snapshot (d : Catalogue) (edge : Link) (witness : Option Board) (serial : Nat) : Audit (Snapshot × Result) := do
  let m ← readSnapshot serial
  let f := facts d m
  let cs ← readGroups f m
  let gs ← cross cs
  let u ← follow m f ⟨gs,edge⟩
  let out ← readTerminal m f u
  unless verify f edge cs gs u.steps.toList out do
    failAt s!"verification failed for snapshot {serial}"
  if let some b := witness then
    ensure (allSeats.all fun x => (f.menu x).contains (b x)) "known answer absent on input"
    let some accepted := out | failAt "rejected known answer"
    ensure (allSeats.all fun x => (accepted x).contains (b x)) "known answer erased"
    count "witness_preserved"
  count "verified"
  return (m,out)

def audit (d : Catalogue) (edge : Link) (witness : Option Board := none) : Audit Stats := do
  let mut n := 0
  let total := (← get).lines.size
  for _ in [:total] do
    if (← peek) != "I" then break
    n := n+1
    discard <| snapshot d edge witness n
  ensure (n > 0 && (← read "END") == [n]) "missing snapshots or wrong footer"
  ensure ((← get).i == total) "extra records"
  return (← get).stats

end Gold
