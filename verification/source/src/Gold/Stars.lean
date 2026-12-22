import Gold.Contacts

/- Remove a dynamic assumption from the chain. If the true complete
   four-piece neighbourhood has its frame bit in the archive, every
   partial view of the same neighbourhood also has that bit.
   Check the actual decoded masks, including all wildcard axes. -/
namespace Gold.Stars

def degree (d : Catalogue) (t j : Nat) := d.mates[3*t+j]!.size
def mask (d : Catalogue) (t i j k : Nat) :=
  d.stars[t]![(i*(degree d t 1+1)+j)*(degree d t 2+1)+k]!

def projections (d : Catalogue) : Bool :=
  (List.range 160).all fun t =>
    let a := degree d t 0
    let b := degree d t 1
    let c := degree d t 2
    (List.range (a+1)).all fun i =>
    (List.range (b+1)).all fun j =>
    (List.range (c+1)).all fun k =>
      let old := mask d t i j k
      [i,a].all fun u => [j,b].all fun v => [k,c].all fun w =>
        old &&& mask d t u v w == old

abbrev Axis := Array Nat

structure Related (d : Catalogue) (t : Nat) (r q : Axis) : Prop where
  rsize : r.size = 3
  qsize : q.size = 3
  bounded : ∀ j, j < 3 → r[j]! ≤ degree d t j
  projected : ∀ j, j < 3 → q[j]! = r[j]! ∨ q[j]! = degree d t j

variable {d : Catalogue} {x : Seat} {p : Pose} {t : Nat} {r q : Axis}

theorem zero (d : Catalogue) (t : Nat) : Related d t #[0,0,0] #[0,0,0] := by
  refine ⟨rfl,rfl,?_,fun _ _ => Or.inl rfl⟩
  intro j h
  have : j = 0 ∨ j = 1 ∨ j = 2 := by omega
  rcases this with rfl|rfl|rfl <;> exact Nat.zero_le _

theorem cell (a : Axis) (h : a.size = 3) (i u j : Nat) (sm : j < 3) :
    (a.set! i u)[j]! = if i = j then u else a[j]! := by
  rw [getElem!_pos (a.set! i u) j (by simpa [h] using sm),getElem!_pos a j (by omega)]
  exact Array.getElem_setIfInBounds _

theorem update (was : Related d t r q) (l i k : Nat)
    (bound : i ≤ degree d t l) (change : k = i ∨ k = degree d t l) :
    Related d t (r.set! l i) (q.set! l k) := by
  refine ⟨by simp [was.rsize],by simp [was.qsize],?_,?_⟩
  · intro j hj
    rw [cell r was.rsize _ _ _ hj]
    split
    · next same => subst j; exact bound
    · exact was.bounded j hj
  · intro j hj
    rw [cell r was.rsize _ _ _ hj,cell q was.qsize _ _ _ hj]
    split
    · next same => subst j; exact change
    · exact was.projected j hj

theorem mask_safe (passed : projections d = true) (small : t < 160)
    (sub : Related d t r q) (f : Nat)
    (live : (mask d t r[0]! r[1]! r[2]!).testBit f = true) :
    (mask d t q[0]! q[1]! q[2]!).testBit f = true := by
  have row := List.all_eq_true.mp passed _ (List.mem_range.mpr small)
  have at0 := List.all_eq_true.mp row _ (List.mem_range.mpr (Nat.lt_succ_of_le (sub.bounded 0 (by decide))))
  have at1 := List.all_eq_true.mp at0 _ (List.mem_range.mpr (Nat.lt_succ_of_le (sub.bounded 1 (by decide))))
  have at2 := List.all_eq_true.mp at1 _ (List.mem_range.mpr (Nat.lt_succ_of_le (sub.bounded 2 (by decide))))
  have mem (j : Nat) (h : j < 3) : q[j]! ∈ [r[j]!,degree d t j] := by
    simpa using sub.projected j h
  have u := List.all_eq_true.mp at2 _ (mem 0 (by decide))
  have v := List.all_eq_true.mp u _ (mem 1 (by decide))
  have w := List.all_eq_true.mp v _ (mem 2 (by decide))
  have bits := congrArg (fun n : Nat => n.testBit f) (eq_of_beq w)
  simpa only [Nat.testBit_and,live,Bool.true_and] using bits

-- The named body and return value of starAt. This includes its actual
-- rank lookup, early failure, partial slots and array indexing.
abbrev Cursor := Option Bool × Axis × Axis

def grow (d : Catalogue) (x : Seat) (p : Pose) (sizes : Axis) (s : Nat) :=
  let e := side x p s
  sizes.set! (e%3) (d.mates[e]!.size + 1)

def fill (d : Catalogue) (x : Seat) (p : Pose) (look : PartialBoard)
    (s : Nat) (v : Cursor) : Id (ForInStep Cursor) :=
  let e := side x p s
  let ns := d.mates[e]!
  let y := neighbour x s
  let sizes := grow d x p v.2.2 s
  match look y with
  | none => .yield (none,v.2.1.set! (e%3) ns.size,sizes)
  | some q =>
    let ix := ns.idxOf (side y q (toward y x).get!)
    if ix == ns.size then .done (some false,v.2.1,sizes)
    else .yield (none,v.2.1.set! (e%3) ix,sizes)

def finish (d : Catalogue) (x : Seat) (p : Pose) (v : Cursor) : Bool :=
  let r := v.2.1
  let sizes := v.2.2
  match v.1 with
  | some result => result
  | none =>
    let key := (r[0]! * sizes[1]! + r[1]!) * sizes[2]! + r[2]!
    (d.stars[p/6]![key]!).testBit (frame x p)

def readStar (d : Catalogue) (x : Seat) (p : Pose) (look : PartialBoard)
    (r sizes : Axis) (is : List Nat) : Bool :=
  finish d x p (forIn (m := Id) is (none,r,sizes) (fill d x p look))

theorem original (d : Catalogue) (x : Seat) (p : Pose) (look : PartialBoard) :
    starAt d look x p = readStar d x p look #[0,0,0] #[0,0,0] [0,1,2] := by
  simp only [starAt,Std.Legacy.Range.forIn_eq_forIn_range',readStar,finish,Id.run,bind,pure]
  generalize h : forIn (m := Id) (List.range' 0 [:3].size) ((none,#[0,0,0],#[0,0,0]) : Cursor) _ = v
  have eq : v = forIn (m := Id) [0,1,2] (none,#[0,0,0],#[0,0,0]) (fill d x p look) := by
    rw [← h]
    apply congrArg (forIn (m := Id) ([0,1,2] : List Nat) ((none,#[0,0,0],#[0,0,0]) : Cursor))
    funext i st
    simp only [fill,grow]
    cases look (neighbour x i) <;> rfl
  rw [← eq]
  cases v.1 <;> rfl

abbrev Width (d : Catalogue) (x : Seat) (p : Pose) (sizes : Axis) (is : List Nat) :=
  let out := is.foldl (grow d x p) sizes
  out[1]! == degree d (tile p) 1 + 1 && out[2]! == degree d (tile p) 2 + 1

-- Check indexing independently of all candidate lists. A width
-- disagreement rejects the table before any recorded path is used.
def widths (d : Catalogue) : Bool :=
  allSeats.all fun x => (List.range 960).all fun p =>
    Width d x p #[0,0,0] [0,1,2]

theorem move (d : Catalogue) (x : Seat) (p : Pose) (look : PartialBoard)
    (r sizes : Axis) (i : Nat) (is : List Nat) :
    readStar d x p look r sizes (i::is) =
    (match fill d x p look i (none,r,sizes) with
     | .done out => finish d x p out
     | .yield out => finish d x p (forIn (m := Id) is out (fill d x p look))) := by
  simp only [readStar,List.forIn_cons,bind,pure]
  cases fill d x p look i (none,r,sizes) <;> rfl

theorem axis_degree (d : Catalogue) (x : Seat) (p : Pose) (i : Nat) :
    d.mates[side x p i]!.size = degree d (tile p) (side x p i % 3) := by
  unfold degree
  rw [← Contacts.own x p i,Nat.div_add_mod]

theorem lift_rank (passed : projections d = true) (sm : tile p < 160)
    (look : PartialBoard) (b : Board) (sub : Restriction b look)
    (related : Related d (tile p) r q) (sizes : Axis) (is : List Nat)
    (wide : Width d x p sizes is = true)
    (live : readStar d x p (Tour.full b) r sizes is = true) :
    readStar d x p look q sizes is = true := by
  induction is generalizing sizes r q with
  | nil =>
    simp only [Width,List.foldl_nil,Bool.and_eq_true,beq_iff_eq] at wide
    simp only [readStar,List.forIn_nil,pure,finish,wide.1,wide.2] at live ⊢
    exact mask_safe passed sm related _ live
  | cons i is ih =>
    let e := side x p i
    let y := neighbour x i
    let ix := d.mates[e]!.idxOf (side y (b y) (toward y x).get!)
    have small : ix ≤ degree d (tile p) (e%3) := by
      unfold e
      rw [← axis_degree]
      exact Array.idxOf_le_size
    rw [move] at live ⊢
    by_cases inside : (ix == d.mates[e]!.size) = true
    · simp only [ix,e,y] at inside
      simp [fill,Tour.full,inside,finish] at live
    simp only [ix,e,y] at inside
    simp only [fill,Tour.full,ite_eq_right inside] at live
    cases hz : look (neighbour x i) with
    | none =>
      have now := update related (e%3) ix d.mates[e]!.size small (.inr (axis_degree ..))
      simp only [fill,hz]
      exact ih now (grow d x p sizes i) wide live
    | some pose =>
      have eq := sub _ _ hz
      subst pose
      simp only [fill,hz,ite_eq_right inside]
      exact ih (update related (e%3) ix ix small (.inl rfl)) (grow d x p sizes i) wide live

theorem partial_view (passed : projections d = true) (shape : widths d = true) {b : Board}
    (bound : Chain.Bounded b) (live : ∀ x, starAt d (Tour.full b) x (b x) = true)
    (look : PartialBoard) (sub : Restriction b look) (x : Seat) :
    starAt d look x (b x) = true := by
  have small := bound x
  have shape' := List.all_eq_true.mp (List.all_eq_true.mp shape x (List.mem_finRange x))
    _ (List.mem_range.mpr small)
  have full := live x
  rw [original] at full ⊢
  apply lift_rank passed _ look b sub (zero d _) _ _ shape' full
  simp only [tile,Pose] at *
  omega

#print axioms partial_view

end Gold.Stars
