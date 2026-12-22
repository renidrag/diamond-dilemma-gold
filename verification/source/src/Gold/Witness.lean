import Gold.Physics

/- Positive controls only. Visit every printed line segment exactly
   once, with no input from the worker's routing or connectivity code. -/
namespace Gold

def checkLoop (d : Catalogue) (b : Board) : Except String Unit := do
  let mut total := 0
  for x in allSeats do
    let slots := d.wiring[tile (b x)]!.filter (· != 33)
    if slots.isEmpty then throw "unprinted tile"
    total := total+slots.size
    for s in [:3] do
      let y := neighbour x s
      if !fit d x (b x) y (b y) then throw "witness seam"
  let some first := (List.range 33).find? (fun k => d.wiring[tile (b 0)]![k]! != 33)
    | throw "no starting point"
  let mut x : Seat := 0
  let mut k := first
  let mut visited := Array.replicate (160*33) false
  for _ in [:total/2] do
    let exitSlot := d.wiring[tile (b x)]![k]!
    if exitSlot == 33 then throw "missing connection"
    for j in [k,exitSlot] do
      let id := 33*x.val+j
      if visited[id]! then throw "premature closed component"
      visited := visited.set! id true
    let some i := [0,1,2].find? (fun s => side x (b x) s % 3 == exitSlot/11)
      | throw "no outgoing edge"
    let y := neighbour x i
    let some j := toward y x | throw "non-reciprocal edge"
    k := 11*(side y (b y) j % 3) + 10 - exitSlot%11
    x := y
  if total%2 != 0 || x.val != 0 || k != first then throw "open path"

def loadBoard (d : Catalogue) (txt : String) : Except String Board := do
  let some ps := (txt.trimAscii.toString.splitOn " ").mapM String.toNat? | throw "invalid board"
  unless ps.length == 160 && (ps.map tile).eraseDups.length == 160 do throw "inventory"
  let poses := ps.toArray
  let b := fun (x : Seat) => poses[x.val]!
  for x in allSeats do
    if b x ≥ 960 || b x % 2 != hand x then throw "witness pose"
  checkLoop d b
  let solution : Snapshot := ⟨poses.map some,poses.map basis,160⟩
  for x in allSeats do
    for choice in [:8] do
      let look := fun y => match toward x y with
        | some i => if choice.testBit i then some (b y) else none
        | _ => none
      if !starAt d look x (b x) then throw "true star or projection missing"
    for s in [:3] do
      let gs := cornerChoices d solution [] x (b x) (neighbour x s)
      unless gs.all (fun g => g.any (fun r => r.all (fun (y,q) => b y == q))) do
        throw "true vertex continuation missing"
  return b

end Gold
