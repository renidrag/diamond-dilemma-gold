import Gold.Recovery

/- Formulate the puzzle in undirected terms. Every printed segment is
   an edge and every occupied pair across a seam is another. Connectivity
   of this graph with matching slots is the one-loop requirement.
   The directed walk in the checker is a consequence, not a hypothesis. -/
namespace Gold.Line
open Tour

def wire (d : Catalogue) (b : Board) (p : Point) : Nat :=
  d.wiring[tile (b p.1)]![p.2]!

def other (d : Catalogue) (b : Board) (p : Point) : Point := (p.1,wire d b p)

def Ink (d : Catalogue) (b : Board) (p : Point) : Prop :=
  p.2 < 33 ∧ wire d b p ≠ 33

-- Two geometrically opposed slots, read clockwise on both tiles.
def Across (b : Board) (p q : Point) : Prop :=
  ∃ i j, toward p.1 q.1 = some i ∧ toward q.1 p.1 = some j ∧
    side p.1 (b p.1) i%3 = p.2/11 ∧ side q.1 (b q.1) j%3 = q.2/11 ∧
    p.2%11 + q.2%11 = 10

inductive Path (d : Catalogue) (b : Board) (p : Point) : Point → Prop where
  | here : Ink d b p → Path d b p p
  | printed {u} : Path d b p u → Path d b p (other d b u)
  | seam {u v} : Path d b p u → Across b u v → Ink d b v → Path d b p v

def mark (d : Catalogue) (a k : Nat) : Bool :=
  d.wiring[a/3]![11*(a%3)+k]! != 33

def Matches (d : Catalogue) (b : Board) :=
  ∀ x y i j, toward x y = some i → toward y x = some j →
    ∀ k, k < 11 → mark d (side x (b x) i) k = mark d (side y (b y) j) (10-k)

structure Answer (d : Catalogue) (b : Board) : Prop where
  unique : ∀ x y, tile (b x) = tile (b y) → x = y
  handed : ∀ x, b x % 2 = hand x
  bound : Chain.Bounded b
  matchesSlots : Matches d b
  connected : ∀ u v, Ink d b u → Ink d b v → Path d b u v

-- A catalogue with even one blank piece cannot use the implication
-- from an unfilled seat to an unvisited printed segment.
def printing (d : Catalogue) : Bool :=
  d.wiring.size == 160 && (List.range 160).all fun t =>
    let v := d.wiring[t]!
    v.size == 33 && (List.range 33).any (fun i => v[i]! != 33) &&
    (List.range 33).all (fun i =>
      let j := v[i]!
      j == 33 || (j < 33 && j != i && v[j]! == i))

def encoding (d : Catalogue) : Bool :=
  let bits := slotCodes d
  (List.range 480).all fun a => (List.range 480).all fun e =>
    !((List.range 11).all (fun k => mark d a k == mark d e (10-k))) ||
      bits[a]!.1 == bits[e]!.2

def diagram (d : Catalogue) : Bool := Contacts.mesh && printing d && encoding d

variable {d : Catalogue} {b : Board} {p q r : Point}

structure Sheet (d : Catalogue) (b : Board) : Prop where
  answer : Answer d b
  checked : diagram d = true

theorem limit (ok : Sheet d b) (x : Seat) : tile (b x) < 160 :=
  (Nat.div_lt_iff_lt_mul (by decide : 0 < 6)).mpr (ok.answer.bound x)

theorem side_bound (ok : Sheet d b) (x : Seat) (i : Nat) : side x (b x) i < 480 := by
  have a := Contacts.own x (b x) i
  have m := limit ok x
  exact (Nat.div_lt_iff_lt_mul (by decide : 0 < 3)).mp (show side x (b x) i/3 < 160 from a.symm ▸ m)

theorem seams (ok : Sheet d b) : Seams (linksFrom (slotCodes d)) b := by
  have code := ((Bool.and_eq_true _ _).mp ok.checked).2
  intro x y
  unfold linksFrom
  split
  · rename_i i j hi hj
    have h := List.all_eq_true.mp
      (List.all_eq_true.mp code _ (List.mem_range.mpr (side_bound ok x i)))
      _ (List.mem_range.mpr (side_bound ok y j))
    have pass : (List.range 11).all (fun k =>
        mark d (side x (b x) i) k == mark d (side y (b y) j) (10-k)) = true := List.all_eq_true.mpr
      (fun k hk => beq_iff_eq.mpr (ok.answer.matchesSlots _ _ _ _ hi hj k (List.mem_range.mp hk)))
    simpa only [pass,Bool.not_true,Bool.false_or] using h
  · rfl

theorem ink_at (ok : Sheet d b) (x : Seat) : ∃ k, Ink d b (x,k) := by
  have print := ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp ok.checked).1).2
  have h := List.all_eq_true.mp ((Bool.and_eq_true _ _).mp print).2 _
    (List.mem_range.mpr (limit ok x))
  obtain ⟨k,inside,yes⟩ := List.any_eq_true.mp ((Bool.and_eq_true _ _).mp
    ((Bool.and_eq_true _ _).mp h).1).2
  exact ⟨k,List.mem_range.mp inside,by simpa [wire] using yes⟩

theorem pair (ok : Sheet d b) (ink : Ink d b p) :
    Ink d b (other d b p) ∧ other d b (other d b p) = p := by
  have print := ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp ok.checked).1).2
  have h := List.all_eq_true.mp ((Bool.and_eq_true _ _).mp print).2 _
    (List.mem_range.mpr (limit ok p.1))
  have go := List.all_eq_true.mp ((Bool.and_eq_true _ _).mp h).2 _ (List.mem_range.mpr ink.1)
  have live := ink.2
  unfold wire at live
  simp [live] at go
  refine ⟨⟨go.1.1,?_⟩,Prod.ext rfl go.2⟩
  change wire d b (other d b p) ≠ 33
  have z : wire d b (other d b p) = p.2 := go.2
  rw [z]
  exact Nat.ne_of_lt ink.1

theorem from_printed (ok : Sheet d b) (h : Printed d b p) : Ink d b p := by
  obtain ⟨ne,k,small,eq⟩ := h
  have yes : Ink d b (p.1,k) := ⟨small,fun e => ne (eq.symm.trans e)⟩
  have id : other d b (p.1,k) = p := Prod.ext rfl eq
  exact id ▸ (pair ok yes).1


theorem Across.reverse (edge : Across b p q) : Across b q p := by
  obtain ⟨i,j,a,e,f,g,c⟩ := edge
  exact ⟨j,i,e,a,g,f,(Nat.add_comm _ _).trans c⟩

theorem Across.unique (h : Across b p q) (k : Across b p r) : q = r := by
  obtain ⟨i,j,f,g,l,m,a⟩ := h
  obtain ⟨i',j',f',g',l',m',a'⟩ := k
  obtain ⟨hi,si⟩ := Contacts.direction_of f
  obtain ⟨hi',si'⟩ := Contacts.direction_of f'
  have own : side p.1 (b p.1) i /3 = side p.1 (b p.1) i' /3 :=
    (Contacts.own _ _ _).trans (Contacts.own _ _ _).symm
  have mod := l.trans l'.symm
  have eq : i = i' := Contacts.one_side (x := p.1) (p := b p.1) hi hi' (by omega)
  subst i'
  have pos := si.symm.trans si'
  rw [pos,g'] at g
  have same : j' = j := Option.some.inj g
  subst j'
  rw [pos] at m
  exact Prod.ext pos (by omega)

theorem exists_opposite (ok : Sheet d b) (onP : Ink d b p) :
    ∃ q, Ink d b q ∧ Across b p q := by
  have high := onP.1
  obtain ⟨i,hi,here⟩ := Frames.side_exists p.1 (b p.1) (p.2/11) (by omega)
  have mesh := ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp ok.checked).1).1
  obtain ⟨_,f,j,g⟩ := Contacts.mesh_at mesh p.1 hi
  let y := neighbour p.1 i
  let a := side y (b y) j%3
  let k := 11*a+(10-p.2%11)
  have sm : a < 3 := Nat.mod_lt _ (by decide)
  have mem : k < 33 := by unfold k; omega
  refine ⟨(y,k),⟨mem,?_⟩,i,j,f,g,here,?_,?_⟩
  · have live : mark d (side p.1 (b p.1) i) (p.2%11) = true := by
      unfold mark
      rw [Contacts.own,here,Nat.div_add_mod]
      exact bne_iff_ne.mpr onP.2
    rw [ok.answer.matchesSlots _ _ _ _ f g _ (Nat.mod_lt _ (by decide))] at live
    unfold mark at live
    rw [Contacts.own] at live
    exact bne_iff_ne.mp live
  · change a = k/11
    unfold k
    omega
  · change p.2%11 + k%11 = 10
    unfold k
    omega

theorem hop_across (edge : Across b p q) (onQ : Ink d b q) :
    hop d (full b) p = some (other d b q) := by
  obtain ⟨i,j,f,g,here,there,s⟩ := edge
  obtain ⟨inside,pos⟩ := Contacts.direction_of f
  have hit := Transport.find_exit inside here
  have len : 11*(side q.1 (b q.1) j%3)+10-p.2%11 = q.2 := by omega
  have nz := onQ.2
  simp only [hop,full,hit,pos,landing,g,Option.get!_some,len]
  change (if wire d b q == 33 then none else some (other d b q)) = _
  simp [nz]

def next (d : Catalogue) (b : Board) (p : Point) :=
  (hop d (full b) p).getD p

theorem forward (ok : Sheet d b) (onP : Ink d b p) :
    Ink d b (next d b p) ∧ hop d (full b) p = some (next d b p) := by
  obtain ⟨q,onQ,h⟩ := exists_opposite ok onP
  simpa only [next,hop_across h onQ,Option.getD_some] using
    And.intro (pair ok onQ).1 (rfl : some (other d b q) = some (other d b q))

theorem backward (ok : Sheet d b) (onP : Ink d b p) (onQ : Ink d b q)
    (eq : next d b p = next d b q) : p = q := by
  obtain ⟨v,onV,h⟩ := exists_opposite ok onP
  obtain ⟨w,onW,g⟩ := exists_opposite ok onQ
  simp only [next,hop_across h onV,hop_across g onW,Option.getD_some] at eq
  have same : v = w := (pair ok onV).2.symm.trans
    ((congrArg (other d b) eq).trans (pair ok onW).2)
  subst w
  exact h.reverse.unique g.reverse


-- On the occupied endpoints the step is a finite permutation. Counting
-- the 160 × 33 slots suffices, independent of the number of strokes.
def run (d : Catalogue) (b : Board) (p : Point) : Nat → Point
  | 0 => p
  | n+1 => next d b (run d b p n)

def number (p : Point) := 33*p.1.val + p.2

theorem run_ok (ok : Sheet d b) (onP : Ink d b p) (n : Nat) :
    Ink d b (run d b p n) ∧ walk d b p n = some (run d b p n) := by
  induction n with
  | zero => exact ⟨onP,rfl⟩
  | succ n ih =>
    have h := forward ok ih.1
    exact ⟨h.1,by rw [walk,ih.2]; exact h.2⟩

theorem returns (ok : Sheet d b) (onP : Ink d b p) : ∃ n, run d b p (n+1) = p := by
  by_cases done : ∃ n, run d b p (n+1) = p
  · exact done
  have inj (n m : Nat) (h : run d b p n = run d b p m) : n = m := by
    induction n generalizing m with
    | zero =>
      cases m with
      | zero => rfl
      | succ k => exact False.elim (done ⟨k,h.symm⟩)
    | succ n ih =>
      cases m with
      | zero => exact False.elim (done ⟨n,h⟩)
      | succ m => exact congrArg Nat.succ (ih m (backward ok (run_ok ok onP n).1 (run_ok ok onP m).1 h))
  let samples := (List.range 5281).map (fun n => number (run d b p n))
  have once : samples.Nodup := by
    apply List.pairwise_map.mpr
    apply List.Pairwise.imp _ List.nodup_range
    intro n m diff same
    apply diff
    apply inj
    have sn := (run_ok ok onP n).1.1
    have sm := (run_ok ok onP m).1.1
    unfold number at same
    exact Prod.ext (Fin.ext (by omega)) (by omega)
  have small : samples ⊆ List.range 5280 := by
    intro k hk
    obtain ⟨n,_,rfl⟩ := List.mem_map.mp hk
    have here := (run_ok ok onP n).1.1
    have limit := (run d b p n).1.isLt
    apply List.mem_range.mpr
    unfold number
    omega
  have no := once.length_le_of_subset small
  simp [samples] at no

def Visited (d : Catalogue) (b : Board) (p q : Point) :=
  ∃ n, run d b p n = q

theorem again (h : Visited d b p q) : Visited d b p (next d b q) := by
  obtain ⟨n,rfl⟩ := h
  exact ⟨n+1,rfl⟩

theorem earlier (ok : Sheet d b) (onQ : Ink d b q)
    (h : Visited d b p (next d b q)) : Visited d b p q := by
  obtain ⟨n,eq⟩ := returns ok onQ
  have all (m : Nat) : Visited d b p (run d b q (m+1)) := by
    induction m with
    | zero => exact h
    | succ m ih => exact again ih
  exact eq ▸ all n

-- A printed segment can be traversed either way. Keeping BOTH ends of a
-- visited segment makes this set closed under each undirected graph edge.
theorem along (ok : Sheet d b) (path : Path d b p q) :
    Ink d b q ∧ (Visited d b p q ∨ Visited d b p (other d b q)) := by
  induction path with
  | here onP => exact ⟨onP,.inl ⟨0,rfl⟩⟩
  | printed _ ih =>
    obtain ⟨new,inv⟩ := pair ok ih.1
    exact ⟨new,by rw [inv]; exact ih.2.symm⟩
  | @seam u v _ edge onV ih =>
    refine ⟨onV,?_⟩
    rcases ih.2 with seen|seen
    · have reached := again seen
      simp only [next,hop_across edge onV,Option.getD_some] at reached
      exact Or.inr reached
    · refine Or.inl (earlier ok onV ?_)
      simpa only [next,hop_across edge.reverse ih.1,Option.getD_some] using seen

theorem through_all (ok : Sheet d b) : ThroughAll d b := by
  intro p printed x
  obtain ⟨j,onX⟩ := ink_at ok x
  have onP := from_printed ok printed
  have connected := ok.answer.connected _ _ onP onX
  rcases (along ok connected).2 with ⟨n,h⟩|⟨n,h⟩
  · exact ⟨n,j,(run_ok ok onP n).2.trans (congrArg some h)⟩
  · exact ⟨n,wire d b (x,j),(run_ok ok onP n).2.trans (congrArg some h)⟩

theorem complete (ok : Sheet d b) : Contacts.Complete d b :=
  ⟨ok.answer.unique,ok.answer.handed,ok.answer.bound,seams ok,through_all ok⟩

#print axioms complete

end Gold.Line
