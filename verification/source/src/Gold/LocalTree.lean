import Gold.Survival

/- A different proof checker for the precomputed four-piece exclusions.
   The offer knows a split location only. Lean reconstructs all candidates
   and reads a complete proof for each one in order. Counters, search
   failures and an exhausted budget have no opcode. -/
namespace Gold.LocalTree

def vacant (r : Row) (x : Seat) := (claimed r x).isNone

def clean (d : Catalogue) (r : Row) (x : Seat) (p : Pose) :=
  r.all (compatible (x,p)) && [0,1,2].all fun j =>
    let y := neighbour x j
    match claimed r y with
    | none => true
    | some q => fit d x p y q

def contact (d : Catalogue) (r : Row) (x : Seat) (j : Nat) : Option (List Pose) := do
  let y := neighbour x j
  let q ← claimed r y
  let i ← toward y x
  let s ← toward x y
  return (d.screened[side y q i]!.toList.map (facePose x s)).filter (clean d r x)

def options (d : Catalogue) (r : Row) (x : Seat) : Option (List Pose) :=
  let choices := (contact d r x 0).or ((contact d r x 1).or (contact d r x 2))
  choices.map fun ps => ps.mergeSort (fun p q => side x p 0 ≤ side x q 0)

def invalidCorner (d : Catalogue) (r : Row) (x : Seat) (j : Nat) : Bool :=
  let c := (x,j)
  let a := Ring.left c
  let z := Ring.right c
  match claimed r x, claimed r a.1, claimed r z.1 with
  | some p,some u,some v =>
    Ring.paths d (side a.1 u a.2) (side z.1 v z.2) (fun path =>
      let codes := [side x p j,side a.1 u a.2,side z.1 v z.2] ++ path
      let body := Ring.decodePath (Ring.points c) codes
      !decide (codes.map (· / 3)).Nodup || !Projection.joined body r ||
        Ring.disproved d body none) (Ring.opening c).length
  | _,_,_ => false

-- Arm screening is a separate local contradiction. Check either
-- the missing star itself or every admissible filling of its last cell.
def noArm (d : Catalogue) (r : Row) (last : Seat) :=
  [0,1,2].any fun i =>
    let y := neighbour last i
    match claimed r y with
    | none => false
    | some q =>
      !starAt d (claimed r) y q || [0,1,2].any fun j =>
        let z := neighbour y j
        if !vacant r z then false else
        match options d r z with
        | none => false
        | some ps => ps.all fun p => !starAt d (claimed ((z,p)::r)) y q

-- All cursors start after the first byte. A zero result denotes
-- unverified. In particular an unread child can never be a contradiction.
def read (data : ByteArray) (i : Nat) := if h : i < data.size then data[i].toNat else 255

def eachChild (test : Pose → Nat → Nat) : List Pose → Nat → Nat
  | [],k => k
  | p::ps,k => let next := test p k
                if next == 0 then 0 else eachChild test ps next

def visit (d : Catalogue) (learn : Bool) (data : ByteArray) :
    Nat → Row → Seat → Nat → Nat
  | 0,_,_,_ => 0
  | fuel+1,r,last,k =>
    let op := read data k
    if h : op < 160 then
      let x : Seat := ⟨op,h⟩
      if vacant r x then
        match options d r x with
        | none => 0
        | some ps => eachChild (fun p => visit d learn data fuel ((x,p)::r) x) ps (k+1)
      else 0
    else if op < 193 then
      if closedAt d (claimed r) 5280 last (op-160) && allSeats.any (vacant r) then k+1 else 0
    else if learn then
      if op == 195 then (if noArm d r last then k+1 else 0) else
      let id := read data (k+1)
      if h : id < 160 then
        let y : Seat := ⟨id,h⟩
        if op == 193 then
          match claimed r y with
          | some p => if starAt d (claimed r) y p then 0 else k+2
          | none => 0
        else
          let t := read data (k+2)
          if op == 194 && t < 3 && invalidCorner d r y t then k+3 else 0
      else 0
    else 0

def arm (x : Seat) (p a b c i : Nat) : Lit :=
  let y := neighbour x i
  let j := side x p i%3
  let e := if j == 0 then a else if j == 1 then b else c
  (y,facePose y (toward y x).get! e)

def startRow (x : Seat) (p a b c : Nat) : Row :=
  (x,p) :: [0,1,2].map (arm x p a b c)

open Contacts

variable {b : Board} {d : Catalogue} {x : Seat} {r : Row} {ps : List Pose}

structure Valid (d : Catalogue) (learn : Bool) (b : Board) : Prop where
  complete : Contacts.Complete d b
  passed : Contacts.test d = true
  geo : Ring.geometry = true
  stars : learn = true → Ring.StarsHold d b

variable {learn : Bool}

theorem same_board (ok : Contacts.Complete d b) {v w : Lit}
    (hv : b v.1 = v.2) (hw : b w.1 = w.2) : compatible v w = true := by
  unfold compatible
  split
  · next h => exact decide_eq_true (hv.symm.trans ((congrArg b h).trans hw))
  · next h =>
    apply decide_eq_true
    rw [← hv,← hw]
    exact fun eq => h (ok.unique _ _ eq)

theorem clean_true (ok : Valid d learn b) (hr : Holds b r) (x : Seat) :
    clean d r x (b x) = true := by
  simp only [clean,Bool.and_eq_true,List.all_eq_true]
  refine ⟨fun _ hw => same_board ok.complete rfl (hr _ hw),?_⟩
  intro j hj
  split
  · rfl
  · rename_i p hp
    rw [← claimed_actual hr hp]
    have geom : mesh = true := by
      have t := ok.passed
      simp only [test,Bool.and_eq_true] at t
      exact t.1.1
    exact fits ok.complete ok.passed _ _ (by simp [(mesh_at geom x hj).2.1])

theorem at_contact (ok : Valid d learn b) (hr : Holds b r) {j : Nat}
    (hit : contact d r x j = some ps) : b x ∈ ps := by
  let y := neighbour x j
  cases src : claimed r y with
  | none => simp [contact,show claimed r (neighbour x j) = none from src] at hit
  | some q =>
    cases hi : toward y x with
    | none => simp [contact,← show y = neighbour x j from rfl,src,hi] at hit
    | some i =>
      cases hs : toward x y with
      | none => simp [contact,← show y = neighbour x j from rfl,src,hi,hs] at hit
      | some s =>
        have mem := Ring.on_edge ok.complete ok.passed hi hs
        rw [claimed_actual hr src] at mem
        simp [contact,← show y = neighbour x j from rfl,src,hi,hs] at hit
        subst ps
        exact List.mem_filter.mpr ⟨List.mem_map.mpr ⟨_,mem,inverse_side (ok.complete.handed x) s⟩,
          clean_true ok hr _⟩

theorem included (ok : Valid d learn b) (hr : Holds b r)
    (hit : options d r x = some ps) : b x ∈ ps := by
  obtain ⟨qs,h,rfl⟩ := Option.map_eq_some_iff.mp hit
  apply (List.mergeSort_perm ..).mem_iff.mpr
  cases a : contact d r x 0 with
  | some _ => simp [a] at h; subst qs; exact at_contact ok hr a
  | none =>
    cases c : contact d r x 1 with
    | some _ => simp [a,c] at h; subst qs; exact at_contact ok hr c
    | none => simp [a,c] at h; exact at_contact ok hr h

theorem restrict_true (hr : Holds b r) : Restriction b (claimed r) :=
  fun _ _ h => claimed_actual hr h

theorem arm_safe (ok : Valid d true b) (hr : Holds b r) (last : Seat) :
    noArm d r last = false := by
  apply Bool.eq_false_iff.mpr
  intro h
  obtain ⟨i,_,h⟩ := List.any_eq_true.mp h
  simp only at h
  split at h
  · cases h
  rename_i q hq
  have actual := claimed_actual hr hq
  rw [← actual,ok.stars rfl _ (restrict_true hr)] at h
  simp only [Bool.not_true,Bool.false_or,List.any_eq_true] at h
  obtain ⟨j,_,bad⟩ := h
  split at bad
  · cases bad
  split at bad
  · cases bad
  rename_i ps captured
  have inside := included ok hr captured
  have miss := List.all_eq_true.mp bad _ inside
  simp [ok.stars rfl _ (restrict_true (add_actual hr _))] at miss

theorem all_join (ok : Contacts.Complete d b) {s : Row} (hs : Holds b s) (hr : Holds b r) :
    Projection.joined s r = true :=
  List.all_eq_true.mpr fun u hu => List.all_eq_true.mpr fun v hv =>
    same_board ok (hs u hu) (hr v hv)

theorem corner_safe (ok : Valid d true b) (hr : Holds b r)
    (x : Seat) {j : Nat} (sm : j < 3) : invalidCorner d r x j = false := by
  apply Bool.eq_false_iff.mpr
  intro h
  let c := (x,j)
  have inside : j ∈ Contacts.directions := by simp [directions]; omega
  obtain ⟨nd,_,orientation⟩ := Ring.local_shape ok.geo (Ring.entry_mem x inside)
  have route := Ring.reachable ok.complete ok.passed orientation
  let qs := (Ring.opening c).map (Ring.code b)
  let all := (Ring.points c).map (Ring.code b)
  let good := Ring.decode_true ok.complete (Ring.points c)
  have no := Ring.not_disproved ok.complete (ok.stars rfl) good none
  have join := all_join ok.complete good hr
  have different := Ring.distinct ok.complete nd
  have bound : qs.length = (Ring.opening c).length := List.length_map _
  simp only [invalidCorner] at h
  split at h
  · rename_i p u v hp hu hv
    rw [← claimed_actual hr hp,← claimed_actual hr hu,← claimed_actual hr hv] at h
    rw [← bound] at h
    have falseHit := Ring.includes_path route h
    change (!decide (all.map (· / 3)).Nodup ||
      !Projection.joined (Ring.decodePath (Ring.points c) all) r ||
      Ring.disproved d (Ring.decodePath (Ring.points c) all) none) = true at falseHit
    simp only [all,c] at no join falseHit
    simp [no,join,-List.map_map,different] at falseHit
  · cases h

theorem child_fails {f : Pose → Nat → Nat} {p : Pose}
    (inside : p ∈ ps) (fail : ∀ n, f p n = 0) (k : Nat) : eachChild f ps k = 0 := by
  induction ps generalizing k with
  | nil => cases inside
  | cons a ps ih =>
    by_cases eq : p = a
    · subst a; simp [eachChild,fail]
    have h : p ∈ ps := (List.mem_cons.mp inside).resolve_left eq
    simp [eachChild,ih h]

theorem cannot_refute (ok : Valid d learn b) (hr : Holds b r)
    (data : ByteArray) (fuel : Nat) (last : Seat) (k : Nat) :
    visit d learn data fuel r last k = 0 := by
  induction fuel generalizing r last k with
  | zero => rfl
  | succ n ih =>
    simp only [visit]
    split
    · split
      · split
        · rfl
        · rename_i ps hit
          exact child_fails (included ok hr hit) (fun _ => ih (add_actual hr _) _ _) _
      · rfl
    split
    · split
      · rename_i success
        simp only [Bool.and_eq_true,List.any_eq_true] at success
        obtain ⟨x,_,none⟩ := success.2
        have empty : ∃ z, claimed r z = Option.none := ⟨x,by simpa [vacant] using none⟩
        have fail := Tour.no_short ok.complete.tour (restrict_true hr) empty 5280 last (read data k-160)
        exact False.elim (Bool.false_ne_true (fail.symm.trans success.1))
      · rfl
    split
    · rename_i on
      subst learn
      split
      · simp [arm_safe ok hr]
      split
      · split
        · split
          · rename_i p hp
            simp [← claimed_actual hr hp,ok.stars rfl _ (restrict_true hr)]
          · rfl
        · split
          · rename_i accepted
            simp only [Bool.and_eq_true,decide_eq_true_eq] at accepted
            have bad := accepted.2
            rw [corner_safe ok hr _ accepted.1.2] at bad
            cases bad
          · rfl
      · rfl
    · rfl

#print axioms cannot_refute

end Gold.LocalTree
