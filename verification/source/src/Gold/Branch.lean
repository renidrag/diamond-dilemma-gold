import Gold.Replay
import Gold.Vertex

namespace Gold

-- A replay prefix follows one previously scheduled sibling. Only at
-- and below that job may we claim full branching.
def fullSplit (menu issued : List Pose) : Bool :=
  decide issued.Nodup && subset menu issued && subset issued menu

theorem split_exact {menu issued : List Pose} (check : fullSplit menu issued = true) :
    issued.Nodup ∧ ∀ p, p ∈ menu ↔ p ∈ issued := by
  simp only [fullSplit,Bool.and_eq_true,decide_eq_true_eq] at check
  exact ⟨check.1.1,fun _ => ⟨subset_member check.1.2,subset_member check.2⟩⟩

theorem branches_sound {d : Catalogue} {m : Snapshot} {edge : Link}
    {b : Board} {out : Seat → List Pose} {x : Seat} {issued : List Pose}
    {cs : List Certificate} {gs : Blocks} {ops : List Op}
    (ok : Physical d b) (start : Incoming m b) (seams : Seams edge b)
    (accepted : verify (facts d m) edge cs gs ops (some out) = true)
    (split : fullSplit (out x) issued = true) : issued.Nodup ∧ b x ∈ issued := by
  obtain ⟨once,all⟩ := split_exact split
  exact ⟨once,(all _).mp (physical_sound ok start seams accepted x)⟩

#print axioms branches_sound

def readBranch (tag : String) : Audit (List Nat) := do
  let s ← get
  let some line := s.tree[s.j]? | failAt s!"missing branch record {tag}"
  ensure (line.tag == tag) s!"branch {s.j+1}, expected {tag}, got {line.tag}"
  set {s with j := s.j+1}
  return line.fields

def branchTag : Audit String := do
  let s ← get
  return (s.tree[s.j]?.map Line.tag).getD ""

def statistic (key : String) : Audit Nat := do
  return (← get).stats.getD key 0

def mix (h : UInt64) (value : Nat) : UInt64 := (h ^^^ value.toUInt64)*1099511628211

-- Independently hash the decoded post-filter domains, including singleton
-- bits at assigned seats. Test both the incoming job and each exported job.
def fingerprint (m : Snapshot) (out : Seat → List Pose) : Nat := Id.run do
  let mut h := 1
  for x in allSeats do
    h := mix h ((m.fixed[x.val]!.map (·+1)).getD 0)
    let poses := out x
    h := mix h poses.length
    let bits := poses.foldl (fun (v : Bits) p => v.modify (p/64) (· ||| (1 <<< (p%64))))
      (Array.replicate 15 0)
    for word in bits do h := mix h word
  return (mix h 1).toNat

structure Job where
  d : Catalogue
  edge : Link
  route : List Nat
  key : Nat
  budget : Nat


structure Prior where
  fixed : Array (Option Pose)
  poses : Seat → List Pose
  masks : Menus

def asBits (poses : List Pose) : Bits :=
  poses.foldl (fun bits p => bits.modify (p/64) (· ||| (1 <<< (p%64)))) (Array.replicate 15 0)

def original : Prior :=
  let up := (List.range 480).map fun j => 2*j
  let down := (List.range 480).map fun j => 2*j+1
  let u := asBits up
  let v := asBits down
  ⟨Array.replicate 160 none,fun x => if hand x == 0 then up else down,
    allSeats.toArray.map fun x => if hand x == 0 then u else v⟩

def stages := #["assignment","original","return","arc","window","fixed_star","ray","centre"]

-- A second check under the more local hypothesis that the menus at
-- entry to the ray stage were sound. Restore all reported edge losses
-- before replaying any of them. This separates an unproved premise
-- upstream from a bug in these two deductions.
def roomEverywhere (m : Grid) : Bool :=
  allSeats.all fun x => (List.range 15).any fun j => m[15*x.val+j]! != 0

def checkOrdered (d : Catalogue) (after : Grid) (fields : List Nat) (failed : Bool) :
    Audit Unit := do
  ensure (after.size == 2400 && fields.length % 2 == 0) "bad edge trace"
  let mut before := after
  let mut edits := #[]
  let mut rest := fields
  let mut cleared := 0
  for _ in [:fields.length/2] do
    let k::w::more := rest | failAt "short edge trace"
    rest := more
    if k/2400 < 6 then continue
    let pos := k%2400
    let x ← seat (pos/15)
    let j : Fin 15 := ⟨pos%15,by omega⟩
    ensure (k/2400 ≤ 7 && w < 2^64 && w > 0 && before[pos]! &&& w == 0) "overlapping edge losses"
    before := before.modify pos (· ||| w)
    edits := edits.push (⟨x,j,w⟩ : Edit)
    cleared := cleared + bitCount w
  ensure (roomEverywhere before) "empty input to edge test"
  let got := edits.toList.foldl (replayWord d) before
  ensure (got == after && roomEverywhere got == !failed) "unjustified ordered seam deletion"
  count (if failed then "edge_stops" else "edge_calls")
  count (if failed then "edge_stop_deletions" else "edge_deletions") cleared

-- These labels are diagnostic. A label cannot authorise a deletion.
-- Reconcile the mask deltas against the two actual calls, and classify
-- proposals only after testing them independently.
def attributeLosses (d : Catalogue) (prior : Prior) (m : Snapshot) (gaps : Array Nat)
    (fields : List Nat) (lost openCount : Nat) : Audit Unit := do
  let mut grid := (Array.range 2400).map fun i => m.dom[i/15]![i%15]! ||| gaps[i]!
  let mut covered := Array.replicate 8 0
  let mut vertex := 0
  let mut extra := 0
  let mut splitCount := 0
  let mut seen := Array.replicate 2400 0
  let mut removed := Array.replicate 8 0
  let mut unknown := Array.replicate 8 0
  let mut prev := 0
  let mut rest := fields
  ensure (fields.length % 2 == 0) "odd stage payload"
  for _ in [:fields.length / 2] do
    let k::w::more := rest | failAt "short stage payload"
    let phase := k/2400
    let pos := k%2400
    let x := pos/15
    let j := pos%15
    ensure (phase > 0 && phase < 8 && phase ≥ prev && w > 0 && m.fixed[x]!.isNone &&
      w &&& prior.masks[x]![j]! == w && w &&& m.dom[x]![j]! == 0 &&
      w &&& seen[pos]! == 0) "stage delta not a unique input deletion"
    prev := phase
    let openBits := w &&& gaps[pos]!
    if openBits != 0 then
      let old := grid[pos]!
      let target ← seat x
      grid := resolveWord d grid target j openBits
      let unresolved := grid[pos]! &&& openBits
      if phase < 6 && unresolved != 0 then
        let menus := narrowGrid prior.poses grid
        for i in [:64] do
          if !unresolved.testBit i then continue
          if vertexCut d menus target (64*j+i) then
            vertex := vertex+1
          else if assumeCut d menus target (64*j+i) then
            extra := extra+1
          else if splitAfter d menus target (64*j+i) then
            splitCount := splitCount+1
          else continue
          grid := grid.modify pos (fun value => without value (2^i))
      covered := covered.modify phase (· + bitCount (old ^^^ grid[pos]!))
    seen := seen.modify pos (· ||| w)
    removed := removed.modify phase (· + bitCount w)
    unknown := unknown.modify phase (· + bitCount (w &&& gaps[pos]!))
    rest := more
  removed := removed.set! 0 (lost - removed.toList.sum)
  unknown := unknown.set! 0 (openCount - unknown.toList.sum)
  let remaining := openCount - covered.toList.sum
  count "ordered_explanations" (covered.toList.sum-vertex-extra-splitCount)
  count "split_explanations" splitCount
  count "assumption_explanations" extra
  count "vertex_explanations" vertex
  ensure (remaining == 0 && grid == m.dom.flatMap id)
    s!"unproved input change in call {← statistic "snapshots"}, outstanding poses {remaining}"
  for i in [:8] do
    if removed[i]! > 0 then count ("loss_" ++ stages[i]!) removed[i]!
    if unknown[i]! > 0 then count ("gap_" ++ stages[i]!) unknown[i]!

def transition (d : Catalogue) (prior : Prior) (x : Seat) (p : Pose) (m : Snapshot)
    (fields : List Nat) : Audit Unit := do
  ensure (prior.fixed[x.val]!.isNone && validBit prior.masks[x.val]! p)
    "attempt outside parent"
  let mut extra := []
  let mut lost := 0
  for y in allSeats do
    let j := y.val
    match prior.fixed[j]!,m.fixed[j]! with
    | some q,some w => ensure (q == w) "changed earlier assignment"
    | some _,none => failAt "missing earlier assignment"
    | none,some w =>
      ensure (validBit prior.masks[j]! w) "assignment outside parent"
      if y != x then extra := (y,w)::extra
    | none,none =>
      let bits := prior.masks[j]!
      let now := m.dom[j]!
      for i in [:15] do
        if bits[i]! &&& now[i]! != now[i]! then failAt "option not in parent"
      lost := lost + size bits - size now
  if !extra.isEmpty then
    ensure (forcedChain d (choose prior.poses x p) extra extra.length) "unjustified extra assignment"
    count "assignment_chains"
    count "extra_assignments" extra.length
  let v := placedOptions prior.poses fun z => m.fixed[z.val]!
  let paid := occupied v
  let mut gaps := Array.replicate 2400 0
  let mut openCount := 0
  for y in allSeats do
    if m.fixed[y.val]!.isSome then continue
    let before := prior.masks[y.val]!
    let now := m.dom[y.val]!
    if before == now then continue
    for q in prior.poses y do
      if !validBit now q && plausible d v paid y q then
        gaps := gaps.modify (15*y.val+q/64) (· ||| (1 <<< (q%64)))
        openCount := openCount+1
  checkOrdered d (m.dom.flatMap id) fields false
  attributeLosses d prior m gaps fields lost openCount
  count "input_deleted" lost
  count "input_confirmed" (lost-openCount)
  count "input_after_direct" openCount
  if openCount > 0 then count "inputs_needing_further_checks"

def failedSteps (d : Catalogue) (v : Options) (fields : List Nat)
    (checkVertices := false) : Audit Options := do
  ensure (fields.length % 2 == 0) "odd failure payload"
  let old := independent d v 160
  let mut grid := old.toArray.flatMap asBits
  let mut prev := 0
  let mut rest := fields
  for _ in [:fields.length/2] do
    let id::word::more := rest | failAt "failed stage record"
    let s := id/2400
    let pos := id%2400
    ensure (s ≥ prev && s > 0 && s < 8 && word > 0 && word < 2^64) "failed stage order"
    prev := s
    let x ← seat (pos/15)
    grid := resolveWord d grid x (pos%15) (word &&& grid[pos]!)
    -- Some losses in the recorded prefix require a local vertex proof.
    -- Only use those consequences after establishing them on the wider grid.
    if checkVertices && s < 6 && word &&& grid[pos]! != 0 then
      let menus := narrowGrid (fun y => old[y.val]) grid
      for i in [:64] do
        if !word.testBit i || !grid[pos]!.testBit i then continue
        if vertexCut d menus x (64*(pos%15)+i) then
          grid := grid.modify pos (fun value => without value (2^i))
    rest := more
  -- Reconstruct all unresolved options, including any bits the worker
  -- deleted without a proof. A mere disagreement never counts as false.
  let final : Options := Vector.ofFn fun x =>
    old[x.val].filter fun p => hasPose grid x p
  return final

def doubleCheck (job : Job) (out : Prior) (x : Seat) (p : Pose) (kind : String)
    (fields : List Nat := []) : Audit Unit := do
  if refuted job.d (choose out.poses x p) 160 then
    count (kind ++ "_confirmed")
  else
    let restored ← failedSteps job.d (choose out.poses x p) fields
    if !fields.isEmpty && refuted job.d restored 160 then
      count (kind ++ "_ordered")
    else if kind == "earlier" && closedVertex job.d (independent job.d restored 160) then
      count "earlier_vertex"
    else if kind == "earlier" && oneSplit job.d (independent job.d restored 160) 4 then
      count "earlier_split"
    else if kind == "earlier" && !fields.isEmpty &&
            refuted job.d (← failedSteps job.d (choose out.poses x p) fields true) 160 then
      count "earlier_vertex_ordered"
    else if kind == "earlier" then
      failAt s!"unproved earlier rejection at attempt {← statistic "attempts"}, cell {x.val}, pose {p}"
    else
      -- The independent shortcut can miss a genuine conditional rejection.
      -- The full check and its input proof must already have succeeded here.
      count "conditional_shortcut_inconclusive"

def enteredNode (job : Job) (depth : Nat) (x : Seat) (p : Pose) (parent : Prior) :
    Audit (Option (Snapshot × (Seat → List Pose))) := do
  let tag ← branchTag
  if ["BA","BP","BC"].contains tag then
    ensure (depth > job.route.length && (← readBranch tag).isEmpty) "invalid early return"
    count (if tag == "BA" then "assignment_stops" else
           if tag == "BC" then "branch_check_stops" else "partial_stops")
    count "earlier_stops"
    doubleCheck job parent x p "earlier"
    return none
  let [level,serial,ok] ← readBranch "N" | failAt "malformed node"
  ensure (level == depth && ok ≤ 1) "wrong depth"
  let phase::changes ← readBranch "S" | failAt "missing earlier stage"
  let prev ← statistic "snapshots"
  if serial == prev then
    ensure (depth > job.route.length && ok == 0) "missing conditional call"
    ensure (phase > 0 && phase < 8 && (phase ≥ 6 || changes.isEmpty)) "bad failing stage"
    if phase ≥ 6 then
      let words ← readBranch "F"
      ensure (words.all (· < 2^64)) "failure word overflow"
      checkOrdered job.d words.toArray changes true
    count ("stop_" ++ stages[phase]!)
    count "earlier_filter_stops"
    count "earlier_stops"
    doubleCheck job parent x p "earlier" changes
    return none
  ensure (serial == prev+1) "conditional call order"
  let (m,answer) ← snapshot job.d job.edge none serial
  ensure (m.fixed[x.val]! == some p) "attempted pose not placed"
  ensure (phase == 8) "unfinished earlier filter"
  transition job.d parent x p m changes
  count "from_opening"
  if depth == job.route.length then count "scheduled_from_opening"
  if ok == 0 then count "rejected_from_opening"
  ensure (answer.isSome == (ok == 1)) "conditional verdict not honoured"
  match answer with
  | none =>
    ensure (depth > job.route.length) "rejected replay prefix"
    doubleCheck job parent x p "conditional" changes
    return none
  | some out => return some (m,out)

-- Parse actual depth-first nesting, consuming each attempted pose once.
-- With no frame left, any additional sibling or snapshot is an error.
def visit (job : Job) : Nat → List Nat → Seat → Pose → Prior → Audit Unit
  | 0,_,_,_,_ => failAt "path deeper than board"
  | fuel+1,path,x,p,parent => do
    let depth := path.length
    let some (m,out) ← enteredNode job depth x p parent | return
    let replay := depth < job.route.length
    if depth == job.route.length then
      ensure (path == job.route && fingerprint m out == job.key) "scheduled state differs"
      count "scheduled"
    if !replay && (← statistic "visits") == job.budget then
      let state::trail ← readBranch "E" | failAt "missing export"
      ensure (trail == path && state == fingerprint m out) "exported job differs"
      count "exports"
      return
    if !replay then count "visits"
    if (← branchTag) == "W" then
      let board ← readBranch "W"
      ensure (!replay && m.count == 160 && allSeats.map (fun y => (out y).head!) == board)
        "terminal board differs"
      count "leaves"
      return
    let level::pos::n::total::issued ← readBranch "J" | failAt "missing branch menu"
    let y ← seat pos
    ensure (level == depth && n == total && total == issued.length && n > 0 &&
      m.fixed[pos]!.isNone && fullSplit (out y) issued) "incomplete or repeated branch menu"
    let attempts := if replay then [job.route[depth]!] else issued
    if replay then
      ensure (issued.contains job.route[depth]!) "prefix was not an available candidate"
      count "prefix_menus"
    else count "full_menus"
    let prior : Prior := ⟨m.fixed,out,allSeats.toArray.map fun z => asBits (out z)⟩
    for q in attempts do
      ensure ((← readBranch "A") == [depth,q,y.val,q]) "missing or wrong sibling"
      if !replay then count "attempts"
      visit job fuel (path ++ [q]) y q prior
    ensure ((← readBranch "X") == [depth]) "incomplete unwind"

def auditTree (d : Catalogue) (edge : Link) : Audit Stats := do
  let budget::state::route ← readBranch "H" | failAt "missing job"
  ensure (budget > 0 && !route.isEmpty && route.length ≤ 160) "invalid job"
  let [0,key,pos,p] ← readBranch "A" | failAt "missing opening"
  let x ← seat pos
  ensure (key == route.head! && pos < 16 && tile p == 22 && p%2 == hand x &&
      key == 6*pos+(p%6/2)*2) "wrong piece 23 representative"
  visit ⟨d,edge,route,state,budget⟩ 160 [key] x p original
  ensure ((← readBranch "X") == [0] && (← statistic "scheduled") == 1) "unclosed job"
  let n ← statistic "snapshots"
  ensure ((← read "END") == [n]) "wrong call count"
  let last ← get
  ensure (last.i == last.lines.size && last.j == last.tree.size) "unconsumed branch records"
  return last.stats

end Gold
