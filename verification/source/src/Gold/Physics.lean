import Gold.Proof

/- Read the independent audit's *inputs*, never the C reply buffers.
   Geometry is reconstructed from bands of 7,5,3,1 seats per face.
   A turn through a triangle advances one printed edge in physical
   order. Neither the lower cone nor an inverted seat is a reflection
   symmetry of the whole board. -/
namespace Gold

abbrev Bits := Array Nat
abbrev Menus := Array Bits

def validBit (m : Bits) (p : Pose) : Bool :=
  p < 960 && (m[p/64]!).testBit (p%64)

def members (m : Bits) : List Pose :=
  (List.range 15).flatMap fun j =>
    if m[j]! = 0 then [] else
      (List.range 64).filterMap fun k => if m[j]!.testBit k then some (64*j+k) else none

def basis (p : Nat) : Bits :=
  (Array.replicate 15 0).set! (p/64) (1 <<< (p%64))

structure Snapshot where
  fixed : Array (Option Pose)
  dom : Menus
  count : Nat

def band (x : Seat) : Nat × Nat :=
  let a := x.val % 16
  if a < 7 then (0,7) else if a < 12 then (7,5) else if a < 15 then (12,3) else (15,1)

def hand (x : Seat) : Nat :=
  ((x.val/80) + (x.val%16 - (band x).1)) % 2

def direction (x : Seat) := if hand x = 0 then 1 else 2

def neighbour (x : Seat) (s : Nat) : Seat :=
  let (lo,n) := band x
  let face := x.val / 16
  let i := x.val%16 - lo
  let ring := face/5*80
  let j := if s = 0 then
      if i%2 = 1 then x.val+n-1 else
      if n = 7 then (x.val+80)%160 else x.val-n-1
    else if s = 1 then
      if i = 0 then ring+((face+4)%5)*16+lo+n-1 else x.val-1
    else if i+1 = n then ring+((face+1)%5)*16+lo else x.val+1
  if h : j < 160 then ⟨j,h⟩ else panic! "bad surface index"

def toward (x y : Seat) : Option Nat := [0,1,2].find? fun s => neighbour x s == y

def side (x : Seat) (p : Pose) (s : Nat) : Nat :=
  3*(p/6) + (p%6/2 + 3 - hand x + direction x*s)%3

def facePose (x : Seat) (incoming e : Nat) : Pose :=
  6*(e/3) + 2*((e%3 + hand x + (3-direction x)*incoming)%3) + hand x

def frame (x : Seat) (p : Pose) : Nat :=
  if x.val < 80 then 3*(x.val%16) + p%6/2 else
  let (lo,n) := band x
  3*(2*lo+n-1-x.val%16) + ((p%6+3)%6)/2

-- A corner is named by the two sides of the centre in printed order.
-- Omit the centre and its two immediate neighbours from the walk.
def gap (x : Seat) (s : Nat) : List (Seat × Nat) := Id.run do
  let stop := neighbour x s
  let mut prev := x
  let mut y := neighbour x ((s+direction x)%3)
  let mut path := #[]
  for _ in [:4] do
    let e := (toward y prev).get!
    let w := neighbour y ((e+direction y)%3)
    if w == stop then return path.toList
    path := path.push (w,(toward w y).get!)
    prev := y
    y := w
  panic! "corner does not close"

end Gold
-- Cache only coordinates in the physical ranges. The specification also
-- takes arbitrary natural numbers, so retain the definition elsewhere.
namespace Gold

private def handData : Vector Nat 160 := Vector.ofFn hand
@[inline] def handBySeat (x : Seat) : Nat := handData[x.val]

@[csimp] theorem handBySeat_eq : @hand = @handBySeat := by
  funext x
  simp [handBySeat, handData]

private def adjacentData : Vector (Vector Seat 3) 160 :=
  Vector.ofFn fun x => Vector.ofFn fun i => neighbour x i.val
@[inline] def neighbourBySeat (x : Seat) (i : Nat) : Seat :=
  if h : i < 3 then adjacentData[x.val][i] else neighbour x i

@[csimp] theorem neighbourBySeat_eq : @neighbour = @neighbourBySeat := by
  funext x i
  by_cases h : i < 3 <;> simp [neighbourBySeat, h, adjacentData]

private def towardData : Vector (Vector (Option Nat) 160) 160 :=
  Vector.ofFn fun x => Vector.ofFn (toward x)
@[inline] def towardBySeat (x y : Seat) : Option Nat := towardData[x.val][y.val]

@[csimp] theorem towardBySeat_eq : @toward = @towardBySeat := by
  funext x y
  simp [towardBySeat, towardData]

private def gapData : Vector (Vector (List (Seat × Nat)) 3) 160 :=
  Vector.ofFn fun x => Vector.ofFn fun i => gap x i.val
@[inline] def gapBySeat (x : Seat) (i : Nat) : List (Seat × Nat) :=
  if h : i < 3 then gapData[x.val][i] else gap x i

@[csimp] theorem gapBySeat_eq : @gap = @gapBySeat := by
  funext x i
  by_cases h : i < 3 <;> simp [gapBySeat, h, gapData]
end Gold

namespace Gold
structure Catalogue where
  mates : Array (Array Nat)
  stars : Array (Array Nat)
  fans : Array (Array (Option (List (List Nat))))
  wiring : Array (Array Nat)
  screened : Array (Array Nat) := #[]
  deriving Inhabited

def readU (data : ByteArray) (i n : Nat) : Nat := Id.run do
  let mut v := 0
  for k in [:n] do v := v + (data[i+k]!.toNat <<< (8*k))
  return v

def parseWiring (data : String) : Except String (Array (Array Nat)) := do
  let mut result := #[]
  for line in data.splitOn "\n" do
    if line.isEmpty then continue
    let [id,txt] := line.splitOn " " | throw "catalogue line"
    unless id.toNat? == some (result.size+1) && txt.length == 33 do throw "piece index/size"
    let v := txt.toList.toArray
    let mut wire := #[]
    for j in [:33] do
      unless v[j]!.isDigit do throw "non-digit"
      if v[j]! == '0' then wire := wire.push 33
      else
        let [k] := (List.range 33).filter fun k => k != j && v[k]! == v[j]!
          | throw "unpaired slot"
        wire := wire.push k
    result := result.push wire
  unless result.size == 160 do throw "expected 160 pieces"
  return result

-- Store the three projections as ordinary extra indices. The last rank
-- in each dimension means that the corresponding mate is unspecified.
def readCatalogue (data : ByteArray) (txt : String) : Except String Catalogue := do
  let wiring ← parseWiring txt
  if data.size < 864 then throw "short table header"
  let mut pos := 864
  let mut mates : Array (Array Nat) := #[]
  for e in [:480] do
    let degree := data[384+e]!.toNat
    if degree > 64 || degree == 0 || pos+2*degree > data.size then throw "bad degree"
    let mut ids := #[]
    for _ in [:degree] do
      let v := readU data pos 2
      if v >= 480 || ids.contains v then throw "bad mate"
      ids := ids.push v
      pos := pos+2
    mates := mates.push ids
  let mut stars := #[]
  for t in [:160] do
    let a := mates[3*t]!.size
    let b := mates[3*t+1]!.size
    let c := mates[3*t+2]!.size
    if pos+6*a*b*c > data.size then throw "short star data"
    let mut cells : Array Nat := Array.replicate ((a+1)*(b+1)*(c+1)) 0
    for i in [:a] do
      for j in [:b] do
        for k in [:c] do
          let mask := readU data pos 6
          pos := pos+6
          if mask != 0 then
            for u in [i,a] do
              for v in [j,b] do
                for w in [k,c] do
                  let ix := (u*(b+1)+v)*(c+1)+w
                  cells := cells.modify ix (fun old => old ||| mask)
    stars := stars.push cells
  let mut fans := #[]
  for slots in [1:4] do
    for a in [:480] do
      let b := a-a%3+(a+1)%3
      let mut block := #[]
      for _ in [:mates[a]!.size * mates[b]!.size] do
        if pos >= data.size then throw "short fan table"
        let count := data[pos]!.toNat
        pos := pos+1
        if count > 33 then throw "bad fan length"
        if count == 33 then block := block.push none
        else
          if pos+2*slots*count > data.size then throw "short fan payload"
          let mut paths := []
          for _ in [:count] do
            let mut path := []
            for _ in [:slots] do
              let incoming := readU data pos 2
              if incoming >= 480 then throw "bad fan mate"
              path := incoming :: path
              pos := pos+2
            paths := path.reverse :: paths
          block := block.push (some paths)
      fans := fans.push block
  if pos != data.size then throw "unused catalogue bytes"
  return {mates,stars,fans,wiring}

def claimed (r : Row) (x : Seat) : Option Pose := r.lookup x

def placed (m : Snapshot) (r : Row) (x : Seat) : Option Pose :=
  (claimed r x).or (m.fixed[x.val]!)

def fit (d : Catalogue) (x : Seat) (p : Pose) (y : Seat) (q : Pose) : Bool :=
  match toward x y, toward y x with
  | some i, some j => d.screened[side x p i]!.contains (side y q j)
  | _, _ => false

abbrev PartialBoard := Seat → Option Pose

def starAt (d : Catalogue) (look : PartialBoard) (x : Seat) (p : Pose) : Bool := Id.run do
  let mut ranks := #[0,0,0]
  let mut sizes := #[0,0,0]
  for s in [:3] do
    let e := side x p s
    let ns := d.mates[e]!
    let y := neighbour x s
    sizes := sizes.set! (e%3) (ns.size+1)
    match look y with
    | none => ranks := ranks.set! (e%3) ns.size
    | some q =>
      let ix := ns.idxOf (side y q (toward y x).get!)
      if ix == ns.size then return false
      ranks := ranks.set! (e%3) ix
  let key := (ranks[0]! * sizes[1]! + ranks[1]!) * sizes[2]! + ranks[2]!
  return (d.stars[p/6]![key]!).testBit (frame x p)

def star (d : Catalogue) (m : Snapshot) (r : Row) := starAt d (placed m r)

def leftSeat (y : Seat) (j : Nat) := neighbour y j
def rightSeat (y : Seat) (j : Nat) := neighbour y ((j+direction y)%3)

def fan (d : Catalogue) (y : Seat) (p : Pose) (j : Nat) (u v : Pose) : Option Group := do
  let left := leftSeat y j
  let right := rightSeat y j
  let a := side y p j
  let b := side y p ((j+direction y)%3)
  let i := d.mates[a]!.idxOf (side left u (toward left y).get!)
  let h := d.mates[b]!.idxOf (side right v (toward right y).get!)
  if i ≥ d.mates[a]!.size || h ≥ d.mates[b]!.size then return ← none
  let shape := gap y j
  let key := i*d.mates[b]!.size+h
  let paths ← d.fans[(shape.length-1)*480+a]![key]! -- 33 means no restriction
  return paths.map fun path => shape.zipWith
    (fun (x,entry) e => (x,facePose x entry e)) path

def cornerAt (d : Catalogue) (look : PartialBoard) (y : Seat) (p : Pose)
    (z : Seat) (j : Nat) : Option Group :=
  if leftSeat y j != z && rightSeat y j != z then none
  else match look (leftSeat y j), look (rightSeat y j) with
    | some u,some v => fan d y p j u v
    | _,_ => none

def cornerChoices (d : Catalogue) (m : Snapshot) (r : Row) (y : Seat) (p : Pose)
    (z : Seat) : List Group :=
  [0,1,2].filterMap (cornerAt d (placed m r) y p z)

def adjacent (d : Catalogue) (r : Row) (y z : Seat) (q : Pose) (i : Nat) :=
  let x := neighbour z i
  if x = y then true else
    match claimed r x with
    | none => true
    | some v => fit d z q x v

def propose (d : Catalogue) (m : Snapshot) (r : Row) (y z : Seat) (p : Pose)
    (entry e : Nat) : Option Choice :=
  let q := facePose z entry e
  let next := (z,q)::r
  if validBit m.dom[z.val]! q && [0,1,2].all (adjacent d r y z q) && star d m next y p then
    some {pose := q, corners := cornerChoices d m next y p z}
  else none

-- Use physical contacts, the star frame and original domain. No
-- conditional inventory or fan viability is taken from the recorder.
def contact (d : Catalogue) (m : Snapshot) (r : Row) (y z : Seat) :
    Option (List Choice) :=
  match toward y z, toward z y, claimed r y, placed m r z with
  | some s, some entry, some p, none =>
    some (d.screened[side y p s]!.toList.filterMap (propose d m r y z p entry))
  | _,_,_,_ => none

end Gold

namespace Gold

-- Start at a printed endpoint of a provisional tile. Cross the seam
-- with reversed slots, follow the equal digit on the next tile, and
-- repeat. Returning to the very same endpoint on a partial board is
-- sufficient. A cutoff, an empty seat or a missing slot proves nothing.
def closedAt (d : Catalogue) (look : PartialBoard) (limit : Nat) (root : Seat) (slot : Nat) : Bool := Id.run do
  let mut x := root
  let mut k := slot
  for _ in [:limit] do
    let some p := look x | return false
    let some s := [0,1,2].find? (fun j => (side x p j)%3 == k/11) | return false
    let y := neighbour x s
    let some q := look y | return false
    let h := (side y q (toward y x).get!)%3
    k := d.wiring[q/6]![11*h + 10 - k%11]!
    if k == 33 then return false
    if y == root && k == slot then return true
    x := y
  return false

def impossible (d : Catalogue) (m : Snapshot) (r : Row) : Reason → Bool
  | .seam x y =>
    match claimed r x, claimed r y with
    | some p, some q => (toward x y).isSome && !fit d x p y q
    | _, _ => false
  | .star => r.any fun (x,p) => !star d m r x p
  | .loop => (List.finRange 160).any (fun x => (placed m r x).isNone) &&
      r.any fun (x,p) => (List.range 33).any fun slot =>
        d.wiring[p/6]![slot]! != 33 && closedAt d (placed m r) ((m.count+r.length)*33) x slot

def facts (d : Catalogue) (m : Snapshot) : Facts :=
  let menus := m.dom.map members
  ⟨fun x => menus[x.val]!, contact d m, impossible d m⟩

def allSeats : List Seat := List.finRange 160

def geometryCheck (d : Catalogue) : Except String Unit := do
  for x in allSeats do
    for s in [:3] do
      let y := neighbour x s
      unless x != y && (toward y x).isSome && toward x y == some s do throw "nonreciprocal seam"
      let walk := gap x s
      unless walk.length ≥ 1 && walk.length ≤ 3 do throw "vertex size"
      for e in [:480] do
        let p := facePose x s e
        unless side x p s == e && p%2 == hand x && frame x p < 48 do throw "orientation"
  for a in [:480] do
    for b in d.mates[a]! do
      unless d.mates[b]!.contains a do throw "asymmetric contact"

end Gold
