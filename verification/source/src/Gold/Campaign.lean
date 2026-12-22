import Gold.Batches

/- From a closed collection of checked batches to the unrestricted puzzle.
   In particular we must transport connectedness of the undirected drawing
   itself. The earlier legality theorem alone gives a directed tour. -/
namespace Gold.Campaign
open Tour Transport

variable {d : Catalogue} {b : Board} {g : Transport.Map}

private theorem onto (ok : Good g b) (y : Seat) : ∃ x, g x = y := by
  let xs := allSeats.map g
  have once : xs.Nodup := by
    apply List.pairwise_map.mpr
    exact List.Pairwise.imp (fun h eq => h (ok.unique _ _ eq)) (List.nodup_finRange 160)
  by_cases h : y ∈ xs
  · obtain ⟨x,_,e⟩ := List.mem_map.mp h
    exact ⟨x,e⟩
  · have all : (y::xs) ⊆ allSeats := fun z _ => List.mem_finRange z
    have lim := (List.nodup_cons.mpr ⟨h,once⟩).length_le_of_subset all
    simp [xs,allSeats] at lim

private def atPoint (f : Transport.Map) (p : Point) : Point := (f p.1,p.2)

private theorem liftPath (ok : Good g b) (f : Transport.Map)
    (inv : ∀ x, g (f x) = x) {u v : Point} (h : Line.Path d b u v) :
    Line.Path d (pull g b) (atPoint f u) (atPoint f v) := by
  have ink (p : Point) (hi : Line.Ink d b p) : Line.Ink d (pull g b) (atPoint f p) := by
    simpa only [Line.Ink,Line.wire,atPoint,ok.piece,inv] using hi
  induction h with
  | here hi => exact .here (ink _ hi)
  | @printed w _ ih =>
    have e : atPoint f (Line.other d b w) =
        Line.other d (pull g b) (atPoint f w) := by
      simp only [atPoint,Line.other,Line.wire,ok.piece,inv]
    rw [e]
    exact .printed ih
  | @seam w z _ across hi ih =>
    refine .seam ih ?_ (ink _ hi)
    obtain ⟨i,j,hw,hz,sw,sz,add⟩ := across
    have fw : toward (g (f w.1)) (g (f z.1)) = some i := by simpa only [inv] using hw
    have fz : toward (g (f z.1)) (g (f w.1)) = some j := by simpa only [inv] using hz
    obtain ⟨k,hk,sk⟩ := back ok fw
    obtain ⟨l,hl,sl⟩ := back ok fz
    exact ⟨k,l,hk,hl,by simpa only [atPoint,sk,inv] using sw,
      by simpa only [atPoint,sl,inv] using sz,add⟩

theorem rotate (answer : Line.Answer d b) (ok : Good g b) :
    Line.Answer d (pull g b) := by
  refine ⟨?_,ok.handOK,ok.bound,?_,?_⟩
  · intro x y eq
    rw [ok.piece,ok.piece] at eq
    exact ok.unique _ _ (answer.unique _ _ eq)
  · intro x y i j hi hj k hk
    obtain ⟨a,ha,hx⟩ := link ok hi
    obtain ⟨e,he,hy⟩ := link ok hj
    rw [hx,hy]
    exact answer.matchesSlots _ _ _ _ ha he k hk
  · intro u v hu hv
    let f := fun x => Classical.choose (onto ok x)
    have inv (x : Seat) : g (f x) = x := Classical.choose_spec (onto ok x)
    have undo (x : Seat) : f (g x) = x := ok.unique _ _ (inv (g x))
    have hu' : Line.Ink d b (atPoint g u) := by
      simpa only [Line.Ink,Line.wire,atPoint,ok.piece] using hu
    have hv' : Line.Ink d b (atPoint g v) := by
      simpa only [Line.Ink,Line.wire,atPoint,ok.piece] using hv
    simpa only [atPoint,undo] using
      liftPath ok f inv (answer.connected _ _ hu' hv')

-- Seat order first, then the three correctly handed poses of tile 23.
-- This list is computed without consulting the historical search.
def openings : Group :=
  (allSeats.filter fun x => x.val < 16).flatMap fun x =>
    (List.range 3).map fun k => [(x,132 + 2*k + hand x)]

theorem count : openings.length = 48 := by decide

set_option maxRecDepth 4096 in
theorem distinct : openings.Nodup := by decide

private theorem starts (answer : Line.Answer d b) {y : Seat}
    (small : y.val < 16) (p : tile (b y) = 22) : Covers b openings := by
  let k := b y % 6 / 2
  have h := answer.handed y
  unfold tile at p
  have eq : b y = 132 + 2*k + hand y := by unfold k; simp only [Pose] at *; omega
  refine ⟨[(y,132 + 2*k + hand y)],?_,by simpa [Holds] using eq⟩
  apply List.mem_flatMap.mpr
  exact ⟨y,List.mem_filter.mpr ⟨List.mem_finRange y,decide_eq_true small⟩,
    List.mem_map.mpr ⟨k,List.mem_range.mpr (by unfold k; simp only [Pose] at *; omega),rfl⟩⟩

theorem no_answer
    {gs : List Transport.Map} {ss : List Recovery.Layer}
    (audit : Ground.audit d gs ss = true) {ws : List Linked.Batch}
    (accepted : ∀ w ∈ ws, Linked.evidence d w)
    (ledger : Linked.balanced openings [] (ws.flatMap Linked.boundaries) = true) :
    ¬ ∃ board, Line.Answer d board := by
  rintro ⟨board,answer⟩
  obtain ⟨g,hg,y,small,p,_⟩ := Ground.representative (rule := .schedule80)
    answer audit (by simp [Holds]) (Ground.empty_stable gs)
  obtain ⟨raw,proofs⟩ := (Bool.and_eq_true _ _).mp audit
  simp only [Recovery.checkAll,Bool.and_eq_true] at proofs
  have rot : Transport.covers gs = true := proofs.1.1.1
  have valid := ((Bool.and_eq_true _ _).mp rot).1
  have moved := rotate answer (good (List.all_eq_true.mp valid _ hg) (Line.complete ⟨answer,raw⟩))
  exact Linked.closed_batches (StreamCheck.make d) moved audit accepted ledger (starts moved small p)

#print axioms rotate
#print axioms count
#print axioms distinct
#print axioms no_answer
end Gold.Campaign
