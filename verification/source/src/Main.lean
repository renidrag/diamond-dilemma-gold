import Std.Sync.Mutex
import Gold.Campaign
import Gold.ReadLayers

open Gold

namespace Gold.Parallel
open Recovery

-- A task changes evaluation order. Every factor still has to be true.
def every (xs : List α) (p : α → Bool) : Bool :=
  let tasks := xs.map fun x => Task.spawn fun _ => p x
  tasks.all (·.get)

theorem every_eq (xs : List α) (p : α → Bool) : every xs p = xs.all p := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [every, List.map_cons, List.all_cons, Task.spawn] at *
    rw [ih]

def sweep (d : Catalogue) (learn : Bool) (s : Layer) : Bool :=
  every (List.range 160) fun t =>
    d.mates[3*t]!.toList.all fun a =>
    d.mates[3*t+1]!.toList.all fun e =>
    d.mates[3*t+2]!.toList.all fun u => clause d learn s t a e u

theorem sweep_eq (d : Catalogue) (learn : Bool) (s : Layer) :
    sweep d learn s = Recovery.sweep d learn s := every_eq _ _

def chain (d : Catalogue) (learn : Bool) (goal : Masks) : List Layer → Bool
  | [] => learn && d.stars == goal
  | s::ss => ready d && sweep d learn s && chain {d with stars := s.target} true goal ss

theorem chain_eq (d : Catalogue) (learn : Bool) (goal : Masks) (ss : List Layer) :
    chain d learn goal ss = Recovery.chain d learn goal ss := by
  induction ss generalizing d learn with
  | nil => rfl
  | cons s ss ih => simp only [chain, Recovery.chain, sweep_eq, ih]

def audit (d : Catalogue) (gs : List Transport.Map) (ss : List Layer) :=
  Line.diagram d && (Transport.covers gs && Survival.tableCheck d && Frames.registered d && chain d false d.stars ss)

theorem audit_eq (d : Catalogue) (gs : List Transport.Map) (ss : List Layer) :
    audit d gs ss = Ground.audit d gs ss := by
  simp only [audit, Ground.audit, Recovery.checkAll, chain_eq]

#print axioms audit_eq
end Gold.Parallel

private def check (pass : Bool) (why : String) : IO Unit := do
  unless pass do throw (IO.userError why)

-- Fixed-size little endian fields, read only inside previously checked bounds.
-- The input stream and proof stream are separate. An empty record is a
-- missing proof, never an accepted empty group.
private def checkBlock {d : Catalogue} (index : StreamCheck.Reader d) (rows proofs : ByteArray)
    (limits : Option (Linked.Cursor × Linked.Cursor) := none) : IO (Nat × Nat) := do
  let mut claims : List Linked.Claim := []
  let mut a := 0
  let mut c := 0
  let mut done := 0
  let mut bytes := 0
  while a < rows.size do
    let n := readU rows a 1
    a := a+1
    check (n > 0 && n < 160 && a+3*n+3 ≤ rows.size) "path length"
    let mut r : Row := []
    for _ in [:n] do
      let id := readU rows a 1
      let p := readU rows (a+1) 2
      a := a+3
      if h : id < 160 then
        let x : Seat := ⟨id,h⟩
        check (p < 960 && p%2 == hand x && LocalTree.vacant r x) "path pose"
        r := (x,p)::r
      else throw (IO.userError "path position")
    let id := readU rows a 1
    let m := readU rows (a+1) 2
    a := a+3
    if h : id < 160 then
      let x : Seat := ⟨id,h⟩
      check (m ≤ 480 && a+2*m ≤ rows.size && LocalTree.vacant r x) "split"
      let mut ps := []
      for _ in [:m] do
        let p := readU rows a 2
        a := a+2
        check (p < 960 && p%2 == hand x && !ps.contains p) "issued pose"
        ps := p::ps
      check (c+4 ≤ proofs.size) "missing proof length"
      let len := readU proofs c 4
      c := c+4
      check (c+len ≤ proofs.size) "short proof"
      let data := proofs.extract c (c+len)
      c := c+len
      check (len > 0) "empty certificate"
      if limits.isSome then
        claims := ⟨r,⟨x,ps.reverse⟩,data⟩ :: claims
      else
        check (StreamCheck.accept index r ⟨x,ps⟩ data) s!"unproved row {done}"
      done := done+1
      bytes := bytes+len
    else throw (IO.userError "split position")
  check (a == rows.size && c == proofs.size && a > 0) "extra proof data or empty batch"
  if let some (first,last) := limits then
    let cut : Linked.Cut := ⟨first,claims.reverse,last⟩
    check (Linked.confirmed index cut) "path, certificate or frontier mismatch"
  return (done, bytes)

-- Each worker derives its private index from the same immutable pair of inputs.
private def decode (raw : ByteArray) (txt : String) : Except String Catalogue := do
  physical (← readCatalogue raw txt) false

-- Keep construction inside the worker, outside the serial launch loop.
@[noinline] private def localCatalogue (raw : ByteArray) (txt : String) : IO Catalogue :=
  ReadLayers.unwrap (decode raw txt)

-- The queue is only a scheduling hint. Check the completed indices independently
-- after joining the tasks. A worker exception aborts the entire batch.
private def distribute (raw : ByteArray) (txt : String) (workers n : Nat)
    (run : {d : Catalogue} → StreamCheck.Reader d → Nat → IO Nat) : IO (Nat × Nat) := do
  check (n > 0 && workers > 0) "empty work"
  let cursor ← Std.Mutex.new (0 : Nat)
  let mut tasks := #[]
  for _ in [:min workers n] do
    let task ← IO.asTask (prio := Task.Priority.dedicated) do
      let d ← localCatalogue raw txt
      let index := StreamCheck.make d
      let mut results := #[]
      repeat
        let i ← cursor.atomically do
          let next ← get
          set (next+1)
          return next
        if i >= n then break
        let result ← run index i
        results := results.push (i,result)
      return results
    tasks := tasks.push task
  let mut completed : List Nat := []
  let mut total := 0
  let mut active := 0
  for task in tasks do
    match task.get with
    | .error err => throw err
    | .ok results =>
      if !results.isEmpty then active := active + 1
      for (i,score) in results do
        completed := i :: completed
        total := total + score
  check (Linked.account n completed) "missing, duplicated or unexpected block"
  return (total,active)

private abbrev Parser := StateT Nat (Except String)

private def takeNum (bytes : ByteArray) (n : Nat) : Parser Nat := do
  let k ← get
  if k+n > bytes.size then throw "short number"
  set (k+n)
  return readU bytes k n

private def readPath (bytes : ByteArray) : Parser Row := do
  let n ← takeNum bytes 1
  if n == 0 || n > 160 then throw "empty or oversized boundary"
  let mut row : Row := []
  for _ in [:n] do
    let x ← takeNum bytes 1
    let p ← takeNum bytes 2
    if h : x < 160 then
      let y : Seat := ⟨x,h⟩
      if p ≥ 960 || p%2 != hand y || !LocalTree.vacant row y then throw "invalid boundary"
      row := (y,p)::row
    else throw "bad slot"
  return row

private def readBounds (bytes : ByteArray) : Parser (Row × Group) := do
  let root ← readPath bytes
  let mut exits := []
  for _ in [:(← takeNum bytes 4)] do
    exits := (← readPath bytes)::exits
  return (root,exits.reverse)

-- Split a large job only on row and proof boundaries. This plan predicts
-- the frontier without accepting a single certificate. Each worker must
-- independently reconstruct the cursor from the corresponding raw rows.
private structure Chunk where
  first : Nat
  last : Nat
  base : Nat
  stop : Nat
  count : Nat
  before : Linked.Cursor
  after : Linked.Cursor
  deriving Inhabited

private structure Layout where
  chunks : Array Chunk
  jobs : Nat
  closed : Nat
  exports : Nat
  decisions : Nat

private def layout (rows proofs bounds : ByteArray) (width : Nat) : IO Layout := do
  check (width > 0) "empty block size"
  let mut chunks := #[]
  let mut a := 0
  let mut c := 0
  let mut b := 0
  let mut jobs := 0
  let mut closed := 0
  let mut exports := 0
  let mut decisions := 0
  while b < bounds.size do
    let ((root,out),j) ← ReadLayers.unwrap (readBounds bounds b)
    b := j
    jobs := jobs+1
    if out.isEmpty then closed := closed+1
    exports := exports + out.length
    let firstBlock := chunks.size
    let mut cur := Linked.beginJob root out
    while !(Linked.expose cur.todo cur.exits).todo.isEmpty do
      let first := a
      let base := c
      let before := cur
      let mut n := 0
      while n < width do
        let w := Linked.expose cur.todo cur.exits
        if w.todo.isEmpty then break
        check (a < rows.size) "pending branch without a decision"
        let m := a+1+3*rows[a]!.toNat
        check (m+3 ≤ rows.size && c+4 ≤ proofs.size) "missing query or length"
        let id := rows[m]!.toNat
        let k := readU rows (m+1) 2
        a := m+3
        c := c+4+readU proofs c 4
        check (k ≤ 480 && a+2*k ≤ rows.size && c ≤ proofs.size) "truncated choices or proof"
        if hx : id < 160 then
          let mut kept := []
          for _ in [:k] do
            kept := readU rows a 2 :: kept
            a := a+2
          cur := Linked.advance w ⟨⟨id,hx⟩,kept.reverse⟩
        else throw (IO.userError "split position")
        n := n+1
      check (n > 0) "empty chunk"
      chunks := chunks.push ⟨first,a,base,c,n,before,cur⟩
      decisions := decisions+n
    let cuts := (chunks.extract firstBlock chunks.size).toList
    let ports := cuts.map fun part => (part.before, part.after)
    check (Linked.joins ports (Linked.beginJob root out)) "bad cut or remaining ordered exits"
  check (jobs > 0 && decisions > 0 && b == bounds.size && a == rows.size && c == proofs.size)
    "unconsumed bounds, decisions or certificates"
  return ⟨chunks,jobs,closed,exports,decisions⟩

private def checkChunk {d : Catalogue} (index : StreamCheck.Reader d)
    (rows proofs : ByteArray) (p : Chunk) : IO Nat := do
  let (count,bytes) ← checkBlock index (rows.extract p.first p.last)
    (proofs.extract p.base p.stop) (some (p.before,p.after))
  check (count == p.count) "wrong linked chunk length"
  return bytes

private def checkLinked (raw : ByteArray) (txt : String) (workers : Nat)
    (rows proofs bounds : ByteArray) (width := 256) : IO Unit := do
  let start ← IO.monoNanosNow
  let plan ← layout rows proofs bounds width
  let planned := (← IO.monoNanosNow) - start
  let chunks := plan.chunks
  let (bytes,active) ← distribute raw txt workers chunks.size fun index i =>
    checkChunk index rows proofs chunks[i]!
  check (bytes+4*plan.decisions == proofs.size) "wrong certificate total"
  let elapsed := (← IO.monoNanosNow) - start
  IO.println s!"linked cases={plan.jobs} closed={plan.closed} exported={plan.exports} decisions={plan.decisions} bytes={bytes} missing=0 refused=0 ns={elapsed} planning_ns={planned} blocks={chunks.size} active={active}"
  (← IO.getStdout).flush

-- As in ReadLayers.load, but use the same in-memory catalogue inputs
-- for the one audit and every worker. No worker reopens those files.
private def checkPhysical (raw : ByteArray) (txt dir : String) (workers : Nat) : IO Unit := do
  let d ← localCatalogue raw txt
  let gs ← ReadLayers.readMaps (dir++"/rotations.bin")
  let mut layers : Array Recovery.Layer := #[]
  for i in [2:8] do
    let copy ← ReadLayers.unwrap (readCatalogue (← IO.FS.readBinFile s!"{dir}/table-{i}") txt)
    check (copy.mates == d.mates) "rank mismatch"
    let addr ← IO.FS.readBinFile s!"{dir}/addr-{i}"
    let tape ← IO.FS.readBinFile s!"{dir}/tape-{i}"
    layers := layers.push ⟨copy.stars,addr,tape⟩
  ReadLayers.unwrap (geometryCheck d)
  let audit := if workers == 1 then Ground.audit else Parallel.audit
  check (audit d gs layers.toList) "static audit"
  IO.println s!"static audit passed layers={layers.size} rotations={gs.length}"


-- The same byte array that passed the linked checks supplies each ticket.
-- A session can acknowledge a batch only after it has returned these bytes.
private def session (base archive dir : String) (limit : Nat) : IO Unit := do
  let start ← IO.monoNanosNow
  let raw ← IO.FS.readBinFile archive
  let txt ← IO.FS.readFile "data/catalogue160.txt"
  let some workers := ((← IO.getEnv "LEAN_NUM_THREADS").getD "1").toNat?
    | throw (IO.userError "bad worker count")
  check (workers > 0 && limit > 0) "missing workers or batches"
  checkPhysical raw txt dir workers
  let out ← IO.getStdout
  IO.println s!"setup_ns={(← IO.monoNanosNow) - start} workers={workers}"
  out.flush
  let input ← IO.getStdin
  for i in [:limit] do
    let line ← input.getLine
    check (line == s!"batch {i}\n") "missing or out-of-order request"
    let folder := s!"{base}/{i}"
    let rows ← IO.FS.readBinFile (folder ++ "/rows")
    let proofs ← IO.FS.readBinFile (folder ++ "/proofs.cert")
    let bounds ← IO.FS.readBinFile (folder ++ "/bounds")
    checkLinked raw txt workers rows proofs bounds
    IO.FS.writeBinFile (folder ++ "/checked.bounds") bounds
    IO.println s!"checked {i}"
    out.flush
  check ((← input.getLine) == "end\n" && (← input.getLine) == "") "bad session end"
  IO.println s!"end {limit}"
  out.flush

private def tickets (data : ByteArray) : IO (List Linked.Ticket) := do
  let mut k := 0
  let mut items := []
  while k < data.size do
    let (t,n) ← ReadLayers.unwrap (readBounds data k)
    items := t::items
    k := n
  check (k == data.size && !items.isEmpty) "bad boundary list"
  return items.reverse

private def paths (file : String) : IO Group := do
  let bytes ← IO.FS.readBinFile file
  if bytes.size == 0 then return []
  let ts ← tickets bytes
  check (ts.all fun t => t.2.isEmpty) "expected paths only"
  return ts.map Prod.fst

-- A ledger alone never certifies a computation. The driver must supply
-- exactly the boundaries of accepted batches, once each. Full scope has
-- its own entry point with no caller-supplied starts or outstanding exits.
private def ledger (file : String) (starts owed : Group) : IO Unit := do
  let ts ← tickets (← IO.FS.readBinFile file)
  check (Linked.balanced starts owed ts) "unsettled transfers"
  let exits := (ts.flatMap Prod.snd).length
  IO.println s!"ledger jobs={ts.length} exports={exits} starts={starts.length} owed={owed.length}"

def main (args : List String) : IO Unit := do
  match args with
  | ["session",base,archive,dir,n] =>
    let some limit := n.toNat? | throw (IO.userError "batch count")
    session base archive dir limit
  | ["links",file] => ledger file Campaign.openings []
  | ["subset",file,ins,outs] => ledger file (← paths ins) (← paths outs)
  | _ => throw (IO.userError "expected session, links or subset")
