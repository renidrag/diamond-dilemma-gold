import Gold.Ring

/- A proof obligation for each omitted vertex path. Repeated physical
   pieces cannot witness a solution. Otherwise every possible position
   of this corner must yield a closed circuit or a missing frame bit.
   No corner list is ever used to explain a different corner. -/
namespace Gold.Ring
open Contacts

def decodePath (layout : Shape) (row : List Nat) : Row :=
  layout.zipWith (fun (x,entry) e => (x,facePose x entry e)) row

def shell (d : Catalogue) (r : Row) : Bool :=
  r.any fun z => !starAt d (claimed r) z.1 z.2

-- A fast hint chooses the same printed endpoint on another embedding.
-- The proof repeats the walk at the actual seats. If the hint misses,
-- every endpoint is still available to try.
abbrev Tip := Nat × Nat

def returns (d : Catalogue) (r : Row) (tip : Tip) :=
  match r[tip.1]? with
  | none => false
  | some (x,_) => closedAt d (claimed r) 99 x tip.2

def tips (r : Row) := (List.range r.length).flatMap fun i =>
  (List.range 33).map (i,·)

def missing (r : Row) := (allSeats.take 7).any fun x => (claimed r x).isNone

def disproved (d : Catalogue) (r : Row) (hint : Option Tip) :=
  (missing r && hint.any (returns d r)) || shell d r ||
  (missing r && (tips r).any (returns d r))

def blocked (d : Catalogue) (layouts : List Entry) (codes : List Nat) : Bool :=
  let row := fun u => decodePath (points u) codes
  let guess := layouts.head?.bind fun h =>
    let r := row h
    (tips r).find? (returns d r)
  layouts.all fun u => disproved d (row u) guess

def covered (d : Catalogue) (layouts : List Entry) (a u v : Nat) (allowed : List (List Nat))
    (path : List Nat) : Bool :=
  allowed.contains path ||
  let codes := [a,u,v] ++ path
  !decide (codes.map (· / 3)).Nodup || blocked d layouts codes

def stored (d : Catalogue) (n a u v : Nat) : Option (List (List Nat)) :=
  let i := d.mates[a]!.idxOf u
  let j := d.mates[succEdge a]!.idxOf v
  if i ≥ d.mates[a]!.size || j ≥ d.mates[succEdge a]!.size then none
  else d.fans[(n-1)*480+a]![i*d.mates[succEdge a]!.size+j]!

def sites (n : Nat) := entries.filter fun c => (opening c).length == n

def checkBlock (d : Catalogue) (layouts : List Entry) (n a u v : Nat) :=
  match stored d n a u v with
  | none => true
  | some allowed => paths d u v (covered d layouts a u v allowed) n

def checkSize (d : Catalogue) (n : Nat) :=
  let layouts := sites n
  (List.range 480).all fun a =>
    d.mates[a]!.toList.all fun u =>
    d.mates[succEdge a]!.toList.all fun v =>
    checkBlock d layouts n a u v

def lists (d : Catalogue) : Bool :=
  geometry && [1,2,3].all (checkSize d)

variable {b : Board} {d : Catalogue} {x : Seat} {j : Nat} {r : Row}
    {shape : Shape} {a e : Nat}

theorem decode_true (ok : Contacts.Complete d b) (layout : Shape) :
    Holds b (decodePath layout (layout.map (code b))) := by
  induction layout with
  | nil => simp [Holds,decodePath]
  | cons u us ih =>
    intro z h
    simp only [decodePath,List.map_cons,List.zipWith_cons_cons,List.mem_cons] at h
    rcases h with eq|h
    · subst z
      exact (inverse_side (ok.handed _) _).symm
    · exact ih z h

theorem no_return (ok : Contacts.Complete d b) (trueRow : Holds b r)
    (vacancy : missing r = true) (tip : Tip) : returns d r tip = false := by
  have sub : Restriction b (claimed r) := fun _ _ h => claimed_actual trueRow h
  obtain ⟨x,_,hx⟩ := List.any_eq_true.mp vacancy
  have empty : ∃ z, claimed r z = none := ⟨x,by simpa using hx⟩
  unfold returns
  split
  · rfl
  · exact Tour.no_short ok.tour sub empty _ _ _

def StarsHold (d : Catalogue) (b : Board) :=
  ∀ look, Restriction b look → ∀ x, starAt d look x (b x) = true

theorem not_disproved (ok : Contacts.Complete d b) (stars : StarsHold d b)
    (trueRow : Holds b r) (hint : Option Tip) : disproved d r hint = false := by
  have sub : Restriction b (claimed r) := fun _ _ h => claimed_actual trueRow h
  have sh : shell d r = false := by
    apply Bool.eq_false_iff.mpr
    intro yes
    obtain ⟨z,mem,fail⟩ := List.any_eq_true.mp yes
    simp [← trueRow z mem, stars _ sub] at fail
  cases vacancy : missing r with
  | false => simp [disproved,vacancy,sh]
  | true =>
    have never := no_return ok trueRow vacancy
    cases hint <;> simp [disproved,vacancy,sh,never]

theorem not_blocked (ok : Contacts.Complete d b) (stars : StarsHold d b)
    {layouts : List Entry} {c : Entry} (mem : c ∈ layouts) :
    blocked d layouts ((points c).map (code b)) = false := by
  apply Bool.eq_false_iff.mpr
  intro fail
  have bad := List.all_eq_true.mp fail c mem
  rw [not_disproved ok stars (decode_true ok (points c))] at bad
  cases bad

theorem actual_codes (ok : Contacts.Complete d b) (passed : test d = true)
    (stars : StarsHold d b) (verified : lists d = true)
    {c : Entry} (member : c ∈ entries) {xs : List (List Nat)}
    (lookup : stored d (opening c).length (code b c) (code b (left c)) (code b (right c)) =
      some xs) : (opening c).map (code b) ∈ xs := by
  let a := code b c
  let u := code b (left c)
  let v := code b (right c)
  let n := (opening c).length
  have li : u ∈ d.mates[a]!.toList ∧ v ∈ d.mates[succEdge a]!.toList := by
    change stored d n a u v = some xs at lookup
    simp only [stored] at lookup
    split at lookup
    · cases lookup
    next bad =>
      simp only [Bool.or_eq_true,decide_eq_true_eq,not_or,ge_iff_le,Nat.not_le] at bad
      exact ⟨Array.mem_def.mp (Array.idxOf_lt_size_iff.mp bad.1),
             Array.mem_def.mp (Array.idxOf_lt_size_iff.mp bad.2)⟩
  simp only [lists,Bool.and_eq_true] at verified
  obtain ⟨sitesOK,range,correct⟩ := local_shape verified.1 member
  have nmem : n ∈ [1,2,3] := by simp; unfold n; omega
  have frame : c ∈ sites n := List.mem_filter.mpr ⟨member,by simp [n]⟩
  have sizeOK := List.all_eq_true.mp verified.2 n nmem
  have step := List.all_eq_true.mp sizeOK _ (List.mem_range.mpr (small ok c.1 c.2))
  have block := List.all_eq_true.mp (List.all_eq_true.mp step _ li.1) _ li.2
  change checkBlock d (sites n) n a u v = true at block
  change stored d n a u v = some xs at lookup
  simp only [checkBlock,lookup] at block
  have path := reachable ok passed correct
  have accept := includes_path (accept := covered d (sites n) a u v xs) path
    (by simpa only [List.length_map] using block)
  have exactCodes : [a,u,v] ++ (opening c).map (code b) = (points c).map (code b) := by
    simp only [points,List.map_append,List.map_cons,List.map_nil,a,u,v]
  simp only [covered,exactCodes,decide_eq_true (distinct ok sitesOK),not_blocked ok stars frame] at accept
  simpa using accept

theorem map_none_else {α β : Type} (f : α → β) (c : Bool) (v : Option α) :
    (if c then none else v).map f = (if c then none else v.bind (fun x => some (f x))) := by
  cases c <;> cases v <;> rfl

def atSides (d : Catalogue) (s : Shape) (a b u v : Nat) : Option Group := do
  let i := d.mates[a]!.idxOf u
  let h := d.mates[b]!.idxOf v
  if i ≥ d.mates[a]!.size || h ≥ d.mates[b]!.size then return ← none
  let paths ← d.fans[(s.length-1)*480+a]![i*d.mates[b]!.size+h]!
  return paths.map (decodePath s)

theorem from_store (d : Catalogue) (s : Shape) (a u v : Nat) :
    atSides d s a (succEdge a) u v =
    (stored d s.length a u v).map (List.map (decodePath s)) := by
  simp only [atSides,stored,map_none_else,bind,pure]

theorem from_fan (d : Catalogue) (y : Seat) (p j u v : Nat) :
    fan d y p j u v =
      atSides d (gap y j) (side y p j) (side y p ((j+direction y)%3))
      (side (leftSeat y j) u (toward (leftSeat y j) y).get!)
      (side (rightSeat y j) v (toward (rightSeat y j) y).get!) := by
  unfold atSides decodePath
  simp only [fan]

theorem fan_eq (d : Catalogue) (b : Board) (c : Entry) :
    fan d c.1 (b c.1) c.2 (b (leftSeat c.1 c.2)) (b (rightSeat c.1 c.2)) =
    (stored d (opening c).length (code b c) (code b (left c)) (code b (right c))).map
      (List.map (decodePath (opening c))) := by
  simp only [← from_store,from_fan,rightward,code,opening,left,right]

theorem fan_safe (ok : Contacts.Complete d b) (passed : test d = true)
    (stars : StarsHold d b) (verified : lists d = true)
    (y : Seat) (i : Nat) (inside : i ∈ [0,1,2]) (g : Group)
    (seen : fan d y (b y) i (b (leftSeat y i)) (b (rightSeat y i)) = some g) :
    Covers b g := by
  rw [fan_eq d b (y,i)] at seen
  obtain ⟨xs,lookup,eq⟩ := Option.map_eq_some_iff.mp seen
  subst g
  have present := actual_codes ok passed stars verified (entry_mem y inside) lookup
  exact ⟨_,List.mem_map.mpr ⟨_,present,rfl⟩,decode_true ok _⟩

#print axioms fan_safe

end Gold.Ring
