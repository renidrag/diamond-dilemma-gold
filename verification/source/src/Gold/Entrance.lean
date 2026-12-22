import Gold.Branch

/- A certificate for the whole interval from a parent menu to inventory.
   An edit says what to TRY to prove. It never authorises a deletion.
   In particular the grid used to prove one edit still contains every
   earlier loss for which no independent reason has been found. -/
namespace Gold.Chain

def menu (v : Options) (x : Seat) := v[x.val]
def start : Options := Vector.ofFn original.poses
def picked (v : Options) (a : Lit) := choose (menu v) a.1 a.2
def Bounded (b : Board) := ∀ x, b x < 960

variable {b : Board} {d : Catalogue} {v : Options} {m : Snapshot}

theorem start_safe (ok : Physical d b) (bound : Bounded b) : includes start b := by
  intro x
  have h : b x % 2 = hand x := ok.handed x
  have lim := bound x
  simp only [Pose] at *
  simp only [start,Vector.getElem_ofFn,original]
  split
  · rename_i side
    exact List.mem_map.mpr ⟨b x / 2,List.mem_range.mpr (by omega),by
      change (hand x == 0) = true at side
      simp only [beq_iff_eq] at side
      omega⟩
  · rename_i side
    exact List.mem_map.mpr ⟨b x / 2,List.mem_range.mpr (by omega),by
      change ¬ (hand x == 0) = true at side
      simp only [beq_iff_eq] at side
      have : hand x < 2 := by unfold hand; omega
      omega⟩

theorem pick_safe (inc : includes v b) {a : Lit} (agree : b a.1 = a.2) :
    includes (picked v a) b := by
  intro y
  simp only [picked,choose,Vector.getElem_ofFn]
  split
  · rename_i e
    change y = a.1 at e
    subst y
    exact List.mem_singleton.mpr agree
  · exact inc y

def fixed (m : Snapshot) (x : Seat) := m.fixed[x.val]!

-- Existing singletons need no new proof. Every other assignment, including
-- any implied by a chain of forced placements, needs independent support.
def claims (v : Options) (m : Snapshot) : Row :=
  allSeats.filterMap fun x =>
    if forcedAt v x == fixed m x then none else (fixed m x).map (x,·)

def justifiedFixed (d : Catalogue) (v : Options) (m : Snapshot) : Bool :=
  let xs := claims v m
  xs.isEmpty || forcedChain d v xs xs.length

theorem fixed_safe (ok : Physical d b) (inc : includes v b)
    (check : justifiedFixed d v m = true) : Restriction b (fixed m) := by
  intro x p hp
  by_cases eq : forcedAt v x = fixed m x
  · exact forced_actual inc x p (eq.trans hp)
  have mem : (x,p) ∈ claims v m := by
    refine List.mem_filterMap.mpr ⟨x,List.mem_finRange x,?_⟩
    rw [ite_eq_right (by simpa using eq : ¬(forcedAt v x == fixed m x) = true),hp]
    rfl
  simp only [justifiedFixed,Bool.or_eq_true,List.isEmpty_iff] at check
  rcases check with empty|forced
  · simp [empty] at mem
  · exact forced_sound ok inc forced (x,p) mem

structure Loss where
  phase : Nat
  x : Seat
  j : Fin 15
  mask : Nat

def Loss.pos (e : Loss) := 15*e.x.val + e.j.val

-- The original and extra corner tests, a contradiction under one
-- additional assumption and a bounded split. A limit on the proof
-- search here can only leave a candidate in the wider checker menu.
def corner (d : Catalogue) (v : Options) (x : Seat) (p : Pose) :=
  vertexCut d v x p || assumeCut d v x p || splitAfter d v x p

def corners (d : Catalogue) (v : Options) (e : Loss) (w : Nat) : Nat :=
  combine (List.range 64) fun i =>
    if w.testBit i && corner d v e.x (64*e.j.val+i) then 2^i else 0

def resolveCorner (d : Catalogue) (v : Options) (g : Grid) (e : Loss) (w : Nat) : Grid :=
  let opts := narrowGrid (menu v) g
  g.modify e.pos (fun old => without old (corners d opts e w))

theorem resolveCorner_safe {g : Grid} (ok : Physical d b) (bound : Bounded b)
    (inc : includes v b) (kept : Kept b g) (e : Loss) (w : Nat) :
    Kept b (resolveCorner d v g e w) := by
  intro y
  have before := kept y
  simp only [hasPose] at before
  simp only [hasPose,resolveCorner,Array.getElem?_modify]
  split
  · rename_i same
    have high := bound y
    have small := e.j.isLt
    unfold slotWord Loss.pos at same
    have xy : e.x = y := Fin.ext (by simp only [Pose] at *; omega)
    subst y
    cases src : g[slotWord e.x (b e.x)]? with
    | none => simp [src] at before
    | some old =>
      simp only [src,Option.getD_some] at before
      apply (without_bit ..).mpr
      refine ⟨before,Bool.eq_false_iff.mpr ?_⟩
      intro bad
      obtain ⟨k,_,fail⟩ := combine_bit.mp bad
      split at fail
      · rename_i claimed
        rw [Nat.testBit_two_pow,decide_eq_true_eq] at fail
        have whole : 64*e.j.val+k = b e.x := by simp only [Pose] at *; omega
        have live := narrowed_safe (out := menu v) inc kept
        simp [whole,corner,vertex_safe ok live,assumeCut_safe ok live,
          splitAfter_safe ok live] at claimed
      · simp at fail
  · exact before

def edit (d : Catalogue) (v : Options) (useCorners : Bool) (g : Grid) (e : Loss) : Grid :=
  let w := e.mask &&& (g[e.pos]?.getD 0)
  if w == 0 then g else
  let next := resolveWord d g e.x e.j.val w
  let left := w &&& (next[e.pos]?.getD 0)
  if useCorners && e.phase < 6 && left != 0 then resolveCorner d v next e left else next

theorem edits_safe {g : Grid} (ok : Physical d b) (bound : Bounded b)
    (inc : includes v b) (kept : Kept b g) (flag : Bool) (es : List Loss) :
    Kept b (es.foldl (edit d v flag) g) := by
  induction es generalizing g with
  | nil => exact kept
  | cons e tail ih =>
    apply ih
    simp only [edit]
    split
    · exact kept
    · split
      · exact resolveCorner_safe ok bound inc
          (resolved_safe ok kept bound e.j.isLt e.x _) e _
      · exact resolved_safe ok kept bound e.j.isLt e.x _

-- A fresh bit grid, constructed from lists, including all restored losses.
-- No property of a native memory layout or of a state hash is assumed.
def gridOf (rows : Seat → Bits) : Grid :=
  Array.ofFn fun i : Fin 2400 => (rows ⟨i.val/15,by omega⟩)[i.val%15]!

private theorem seat_word (x k : Nat) (sm : k < 15) :
    (15*x+k)/15 = x ∧ (15*x+k)%15 = k := by omega

theorem grid_at (rows : Seat → Bits) (x : Seat) (p : Pose) (lim : p < 960) :
    hasPose (gridOf rows) x p = (rows x)[p/64]!.testBit (p%64) := by
  have h : slotWord x p < (gridOf rows).size := by
    simp only [gridOf,Array.size_ofFn,slotWord,Pose] at *
    omega
  unfold hasPose
  rw [Array.getElem?_eq_getElem h]
  simp only [gridOf,Array.getElem_ofFn,Option.getD_some]
  have sm : p/64 < 15 := by simp only [Pose] at *; omega
  have ix : (⟨slotWord x p/15,by unfold slotWord; simp only [Pose] at *; omega⟩ : Seat) = x :=
    Fin.ext (seat_word x.val _ sm).1
  have off : slotWord x p % 15 = p/64 := (seat_word x.val _ sm).2
  rw [ix,off]

def putBit (w : Bits) (p : Pose) := w.modify (p/64) (· ||| (1 <<< (p%64)))

theorem list_bit {p : Pose} (lim : p < 960) {xs : List Pose} {w : Bits}
    (len : w.size = 15) (hit : p ∈ xs ∨ w[p/64]!.testBit (p%64) = true) :
    (xs.foldl putBit w)[p/64]!.testBit (p%64) = true := by
  induction xs generalizing w with
  | nil => simpa using hit
  | cons q xs ih =>
    apply ih (w := putBit w q) (by simp [putBit,len])
    simp only [List.mem_cons] at hit
    by_cases later : p ∈ xs
    · exact Or.inl later
    right
    have lt : p/64 < w.size := by simp only [Pose] at *; omega
    have lt' : p/64 < (putBit w q).size := by simpa [putBit] using lt
    rw [getElem!_pos (putBit w q) (p/64) lt']
    simp only [putBit,Array.getElem_modify]
    rcases hit with (eq|h)|on
    · subst q
      simp [Nat.testBit_or,Nat.testBit_shiftLeft]
    · exact False.elim (later h)
    · rw [getElem!_pos w (p/64) lt] at on
      split <;> simp [Nat.testBit_or,on]

def pack (v : Options) :=
  let words := Vector.ofFn (fun x : Seat => asBits (menu v x))
  gridOf (fun y => words[y.val])

theorem pack_safe (bound : Bounded b) (inc : includes v b) : Kept b (pack v) := by
  intro x
  unfold pack
  rw [grid_at _ x _ (bound x)]
  simp only [Vector.getElem_ofFn]
  exact list_bit (bound x) (xs := menu v x) (w := Array.replicate 15 0)
    (by simp) (Or.inl (inc x))

-- The supplied snapshot saves work: no need to question a retained pose.
-- Every loss is put back unless it already has a direct disproof.
def restore (d : Catalogue) (v : Options) (m : Snapshot) : Options :=
  let paid := occupied v
  Vector.ofFn fun x : Seat =>
    let bits := m.dom[x.val]!
    v[x.val].filter fun p => validBit bits p || plausible d v paid x p

theorem restore_safe (ok : Physical d b) (inc : includes v b) (m : Snapshot) :
    includes (restore d v m) b := by
  intro x
  simp only [restore,Vector.getElem_ofFn]
  exact List.mem_filter.mpr ⟨inc x,by simp [plausible_actual ok inc]⟩

def reconstruct (d : Catalogue) (v : Options) (m : Snapshot) (es : List Loss) : Grid :=
  let placed := placedOptions (menu v) (fixed m)
  let wide := restore d placed m
  es.foldl (edit d wide true) (pack wide)

def entrance (d : Catalogue) (v : Options) (m : Snapshot) (es : List Loss) :=
  m.dom.size == 160 && justifiedFixed d v m &&
    reconstruct d v m es == gridOf (fun x => m.dom[x.val]!)

theorem entrance_safe (ok : Physical d b) (bound : Bounded b) (inc : includes v b)
    {es : List Loss} (check : entrance d v m es = true) : Incoming m b := by
  simp only [entrance,Bool.and_eq_true,beq_iff_eq] at check
  have fx := fixed_safe ok inc check.1.2
  have placed := placed_includes (prior := menu v) inc fx
  have live := restore_safe ok placed m
  have kept : Kept b (reconstruct d v m es) := edits_safe ok bound live (pack_safe bound live) true es
  rw [check.2] at kept
  refine ⟨check.1.1, fx, fun x => ?_⟩
  have hit := kept x
  rw [grid_at _ x _ (bound x)] at hit
  simp only [validBit,Bool.and_eq_true,decide_eq_true_eq]
  exact ⟨bound x,hit⟩

-- No snapshot exists for an early rejection. Start at the actual parent,
-- rederive whatever is independently forced and retain all uncertain bits.
def replayLosses (d : Catalogue) (v : Options) (es : List Loss) (useCorners : Bool) :=
  narrowGrid (menu v) (es.foldl (edit d v useCorners) (pack v))

theorem replayLosses_safe (ok : Physical d b) (bound : Bounded b) (inc : includes v b)
    (es : List Loss) (useCorners : Bool) :
    includes (replayLosses d v es useCorners) b :=
  narrowed_safe (out := menu v) inc (edits_safe ok bound inc (pack_safe bound inc) useCorners es)

def early (d : Catalogue) (v : Options) (es : List Loss) :=
  if refuted d v 160 then true else
  let old := independent d v 160
  let partials := replayLosses d old es false
  if !es.isEmpty && refuted d partials 160 then true else
  let last := independent d partials 160
  closedVertex d last || oneSplit d last 4 ||
    (!es.isEmpty && refuted d (replayLosses d old es true) 160)

theorem early_safe (ok : Physical d b) (bound : Bounded b) (inc : includes v b)
    (es : List Loss) : early d v es = false := by
  have ind := independent_safe ok inc 160
  have partials := replayLosses_safe ok bound ind es false
  have last := independent_safe ok partials 160
  have more := replayLosses_safe ok bound ind es true
  simp [early,refuted_sound ok inc,refuted_sound ok partials,closedVertex_safe ok last,
    oneSplit_safe ok last,refuted_sound ok more]

#print axioms entrance_safe
#print axioms early_safe

end Gold.Chain
