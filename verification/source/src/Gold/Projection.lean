import Gold.Vertex

/- A centre and its three neighbours share the three intervening gaps.
   Each gap may choose a different witness, but the centre and all three
   neighbours must be the same for every gap. At a second centre require
   support for both ends of the common edge in one earlier row. -/
namespace Gold.Projection

abbrev Gate := Seat → Pose → Seat → Pose → Bool

def Keeps (gate : Gate) (b : Board) : Prop :=
  ∀ x y, gate x (b x) y (b y) = true

def freely : Gate := fun _ _ _ _ => true

def agrees (r : Row) (x : Seat) (p : Pose) : Bool :=
  r.all fun a => decide (a.1 = x → a.2 = p)

def carry (prior : Group) : Gate := fun x p y q =>
  prior.any fun r => agrees r x p && agrees r y q

def trim (v : Options) (g : Group) : Options :=
  Vector.ofFn fun x => v[x.val].filter (permits g x)

def neighbours (d : Catalogue) (v : Options) (gate : Gate) (x : Seat)
    (p : Pose) (t i : Nat) : List Pose :=
  let y := neighbour x i
  let choices := match toward x y, toward y x with
    | some s, some j => d.screened[side x p s]!.toList.map (facePose y j)
    | _, _ => v[y.val]
  choices.filter fun q => v[y.val].contains q && (i != t || gate x p y q)

def joined (r s : Row) : Bool := r.all fun a => s.all (compatible a)

def live (v : Options) (r : Row) : Bool := r.all fun a => v[a.1.val].contains a.2

def clear (d : Catalogue) (v : Options) (r : Row) (x : Seat) (p : Pose) (i : Nat) : Bool :=
  match claimed r (leftSeat x i), claimed r (rightSeat x i) with
  | some u, some w =>
    match fan d x p i u w with
    | none => true -- omitted long list or insufficient information
    | some g => g.any fun s => live v s && joined s r
  | _,_ => true

def passes (d : Catalogue) (v : Options) (r : Row) (x : Seat) (p : Pose) : Bool :=
  joined r r && starAt d (claimed r) x p && [0,1,2].all (clear d v r x p)

def gather (d : Catalogue) (v : Options) (gate : Gate) (x : Seat) (t : Nat) : Group :=
  v[x.val].flatMap fun p =>
    let ns := neighbours d v gate x p t
    let left := ns 0
    let mid := ns 1
    let right := ns 2
    left.flatMap fun a => mid.flatMap fun u => right.filterMap fun w =>
      let r := [(x,p),(neighbour x 0,a),(neighbour x 1,u),(neighbour x 2,w)]
      if passes d v r x p then some r else none

variable {d : Catalogue} {b : Board} {v : Options} {gate : Gate} {r s : Row} {g : Group}

theorem agree_true (h : Holds b r) (x : Seat) : agrees r x (b x) = true := by
  refine List.all_eq_true.mpr fun a ha => decide_eq_true ?_
  intro eq
  rw [← eq]
  exact (h a ha).symm

theorem carry_safe (cov : Covers b g) : Keeps (carry g) b := by
  obtain ⟨r,mem,h⟩ := cov
  intro x y
  exact List.any_eq_true.mpr ⟨r,mem,Bool.and_eq_true_iff.mpr ⟨agree_true h x,agree_true h y⟩⟩

theorem trim_safe (inc : includes v b) (cov : Covers b g) : includes (trim v g) b := by
  intro x
  simp only [trim,Vector.getElem_ofFn]
  exact List.mem_filter.mpr ⟨inc x,permits_sound cov x⟩

theorem neighbours_safe (ok : Physical d b) (inc : includes v b) (safe : Keeps gate b)
    (x : Seat) (t i : Nat) : b (neighbour x i) ∈ neighbours d v gate x (b x) t i := by
  unfold neighbours
  dsimp only
  refine List.mem_filter.mpr ⟨?_,?_⟩
  · split
    · rename_i j k here there
      have related := ok.joins x (neighbour x i) (by simp [here])
      simp only [fit,here,there,Array.contains_iff_mem] at related
      exact List.mem_map.mpr ⟨_,Array.mem_def.mp related,inverse_side (ok.handed _) k⟩
    · exact inc _
  · simp [inc _,safe _ _]

theorem joined_true (ok : Physical d b) (h : Holds b r) (hs : Holds b s) :
    joined r s = true := by
  refine List.all_eq_true.mpr fun a ha => List.all_eq_true.mpr fun c hc => ?_
  unfold compatible
  split
  · rename_i same
    exact decide_eq_true (by rw [← h a ha,← hs c hc,same])
  · rename_i diff
    apply decide_eq_true
    intro eq
    exact diff (ok.unique _ _ (by rw [h a ha,hs c hc,eq]))

theorem live_true (inc : includes v b) (h : Holds b r) : live v r = true := by
  refine List.all_eq_true.mpr fun a ha => ?_
  rw [← h a ha]
  simpa using inc a.1

theorem clear_true (ok : Physical d b) (inc : includes v b) (h : Holds b r)
    (x : Seat) (i : Nat) (hi : i ∈ [0,1,2]) : clear d v r x (b x) i = true := by
  unfold clear
  split
  · rename_i u w left right
    rw [← claimed_actual h left,← claimed_actual h right]
    split
    · rfl
    · rename_i g src
      obtain ⟨s,mem,hs⟩ := ok.fans x i hi g src
      exact List.any_eq_true.mpr ⟨s,mem,Bool.and_eq_true_iff.mpr
        ⟨live_true inc hs,joined_true ok hs h⟩⟩
  · rfl

theorem passes_true (ok : Physical d b) (inc : includes v b) (h : Holds b r)
    (x : Seat) : passes d v r x (b x) = true :=
  Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr
    ⟨joined_true ok h h,ok.stars _ (fun _ _ src => claimed_actual h src) x⟩,
    List.all_eq_true.mpr (clear_true ok inc h x)⟩

theorem gather_safe (ok : Physical d b) (inc : includes v b) (safe : Keeps gate b)
    (x : Seat) (t : Nat) : Covers b (gather d v gate x t) := by
  let r := [(x,b x),(neighbour x 0,b (neighbour x 0)),(neighbour x 1,b (neighbour x 1)),
            (neighbour x 2,b (neighbour x 2))]
  have hr : Holds b r := add_actual (add_actual (add_actual (add_actual
    (by simp [Holds]) _) _) _) _
  refine ⟨r,?_,hr⟩
  refine List.mem_flatMap.mpr ⟨_,inc x,?_⟩
  refine List.mem_flatMap.mpr ⟨_,neighbours_safe ok inc safe x t 0,?_⟩
  refine List.mem_flatMap.mpr ⟨_,neighbours_safe ok inc safe x t 1,?_⟩
  refine List.mem_filterMap.mpr ⟨_,neighbours_safe ok inc safe x t 2,?_⟩
  exact ite_eq_left (passes_true ok inc hr x)

theorem first_safe (ok : Physical d b) (inc : includes v b) (x : Seat) (t : Nat) :
    Covers b (gather d v freely x t) := gather_safe ok inc (fun _ _ => rfl) x t

-- Later centres can see stronger menus, provided the same answer survives.
-- No inference about a different board or an unrelated sibling follows.
theorem next_safe (ok : Physical d b) (inc : includes v b) (cov : Covers b g)
    (x : Seat) (t : Nat) : Covers b (gather d v (carry g) x t) :=
  gather_safe ok inc (carry_safe cov) x t

theorem contradiction (ok : Physical d b) (inc : includes v b) (safe : Keeps gate b)
    {x : Seat} {t : Nat} (noneLeft : gather d v gate x t = []) : False := by
  obtain ⟨_,h,_⟩ := gather_safe ok inc safe x t
  simp [noneLeft] at h

/-- Returning an option outside the four seats is always conservative.
    There is no need to visit any of them when projecting a local row. -/
def reduceAt (v : Options) (g : Group) (seats : List Seat) : Options :=
  Vector.ofFn fun x => if seats.contains x then v[x.val].filter (permits g x) else v[x.val]

theorem reduceAt_safe (inc : includes v b) (cov : Covers b g) (seats : List Seat) :
    includes (reduceAt v g seats) b := by
  intro x
  simp only [reduceAt,Vector.getElem_ofFn]
  split
  · exact List.mem_filter.mpr ⟨inc x,permits_sound cov x⟩
  · exact inc x

/-- A shorter union calculation may miss rows but cannot discard a
    placement unless the full calculation also found it impossible. -/
theorem shortcut_safe {out : Options} (ok : Physical d b) (inc : includes v b)
    (safe : Keeps gate b) {x : Seat} {t : Nat} {seats : List Seat}
    (check : ∀ i : Seat, ∀ p ∈ (reduceAt v (gather d v gate x t) seats)[i.val], p ∈ out[i.val]) :
    includes out b :=
  fun i => check i _ (reduceAt_safe inc (gather_safe ok inc safe x t) seats i)

#print axioms gather_safe
#print axioms next_safe
#print axioms contradiction
#print axioms shortcut_safe
/- Retain individual endpoint possibilities of the two corner lists
   incident to each contact. A list that was never expanded imposes
   no restriction. A different first row may witness each neighbour. -/

def endpoint (d : Catalogue) (v : Options) (useMenus : Bool) (r : Row)
    (z : Seat) (q : Pose) (a : Lit) (j : Nat) : Bool :=
  match claimed r (leftSeat z j), claimed r (rightSeat z j) with
  | some u, some w =>
    match fan d z q j u w with
    | none => true
    | some paths => paths.any fun s =>
      (!useMenus || (live v s && joined s r)) && agrees s a.1 a.2
  | _,_ => true

def receives (d : Catalogue) (v : Options) (useMenus : Bool) (prior : Group)
    (x z : Seat) (s : Row) : Bool :=
  match claimed s x, claimed s z with
  | some p, some q => s.all fun a => a.1 == x || a.1 == z || prior.any fun r =>
      agrees r x p && agrees r z q && [0,1,2].all (endpoint d v useMenus r z q a)
  | _,_ => true

def passEnds (d : Catalogue) (v w : Options) (useMenus : Bool) (prior : Group)
    (x z : Seat) (t : Nat) : Group :=
  (gather d w (carry prior) x t).filter (receives d v useMenus prior x z)

theorem endpoint_true (ok : Physical d b) (inc : includes v b) (h : Holds b r)
    (useMenus : Bool) (z : Seat) (a : Lit) (ha : b a.1 = a.2)
    (i : Nat) (hi : i ∈ [0,1,2]) : endpoint d v useMenus r z (b z) a i = true := by
  unfold endpoint
  split
  · rename_i u w lft rgt
    rw [← claimed_actual h lft,← claimed_actual h rgt]
    split
    · rfl
    · rename_i paths src
      obtain ⟨s,mem,hs⟩ := ok.fans z i hi paths src
      refine List.any_eq_true.mpr ⟨s,mem,Bool.and_eq_true_iff.mpr ⟨?_,?_⟩⟩
      · exact Bool.or_eq_true_iff.mpr (.inr (Bool.and_eq_true_iff.mpr
          ⟨live_true inc hs,joined_true ok hs h⟩))
      · rw [← ha]
        exact agree_true hs _
  · rfl

theorem receives_true (ok : Physical d b) (inc : includes v b) (cov : Covers b g)
    (hs : Holds b s) (useMenus : Bool) (x z : Seat) :
    receives d v useMenus g x z s = true := by
  unfold receives
  split
  · rename_i p q xp zq
    rw [← claimed_actual hs xp,← claimed_actual hs zq]
    obtain ⟨r,m,h⟩ := cov
    refine List.all_eq_true.mpr fun a ha => Bool.or_eq_true_iff.mpr (.inr ?_)
    exact List.any_eq_true.mpr ⟨r,m,Bool.and_eq_true_iff.mpr
      ⟨Bool.and_eq_true_iff.mpr ⟨agree_true h x,agree_true h z⟩,
       List.all_eq_true.mpr (endpoint_true ok inc h useMenus z a (hs a ha))⟩⟩
  · rfl

theorem endpoints_safe {w : Options} (ok : Physical d b) (inc : includes v b)
    (now : includes w b) (cov : Covers b g) (useMenus : Bool) (x z : Seat) (t : Nat) :
    Covers b (passEnds d v w useMenus g x z t) := by
  obtain ⟨s,m,h⟩ := next_safe ok now cov x t
  exact ⟨s,List.mem_filter.mpr ⟨m,receives_true ok inc cov h useMenus x z⟩,h⟩

#print axioms endpoints_safe
/-- The corner opposite the variable arm is independent of that arm.
    If no path survives even without spending its label, all choices
    of that fourth piece fail. Neither a missing nor a partial list
    suffices. The physical premise applies to this complete group. -/
theorem entire_arm {x : Seat} {i p u w : Nat} (ok : Physical d b) (inc : includes v b)
    (angle : i ∈ [0,1,2]) (list : fan d x p i u w = some g)
    (noneLive : g.any (live v) = false) :
    ¬(b x = p ∧ b (leftSeat x i) = u ∧ b (rightSeat x i) = w) := by
  rintro ⟨rfl,rfl,rfl⟩
  obtain ⟨r,m,h⟩ := ok.fans x i angle g list
  have yes : g.any (live v) = true := List.any_eq_true.mpr ⟨r,m,live_true inc h⟩
  simp [noneLive] at yes

/-- A saved first relation is safe after an intervening inventory check
    that preserves the same putative answer. No positive local witness
    from the earlier, larger menus is used to remove a later option. -/
theorem delayed {w : Options} (ok : Physical d b) (inc : includes v b)
    (now : includes w b) (x : Seat) (i : Nat) (y : Seat) (j : Nat) (seats : List Seat) :
    includes (reduceAt w (gather d w (carry (gather d v freely x i)) y j) seats) b :=
  reduceAt_safe now (next_safe ok now (first_safe ok inc x i) y j) seats

#print axioms entire_arm
#print axioms delayed
end Gold.Projection
