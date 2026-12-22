import Gold.Stars

/- Reconstruct the missing part of a corner in printed edge order.
   A step enters the next piece, crosses to its next printed side,
   then takes one physically possible mate. Direction is fixed by the
   hand of each seat on the aligned surface. -/
namespace Gold.Ring
open Contacts

abbrev Entry := Seat × Nat
abbrev Shape := List Entry
def code (b : Board) (u : Entry) := side u.1 (b u.1) u.2
def forward (u : Entry) := (u.2+direction u.1)%3
def backward (u : Entry) := (u.2+3-direction u.1)%3
def succEdge (a : Nat) := a-a%3+(a+1)%3
def predEdge (a : Nat) := a-a%3+(a+2)%3

theorem rightward (x : Seat) (p : Pose) (i : Nat) :
    side x p ((i+direction x)%3) = succEdge (side x p i) := by
  simp only [side,direction,succEdge,Pose]
  split <;> omega

theorem leftward (x : Seat) (p : Pose) (i : Nat) :
    side x p ((i+3-direction x)%3) = predEdge (side x p i) := by
  simp only [side,direction,predEdge,Pose]
  split <;> omega

def left (u : Entry) : Entry :=
  let z := leftSeat u.1 u.2
  (z,(toward z u.1).get!)

def right (u : Entry) : Entry :=
  let z := rightSeat u.1 u.2
  (z,(toward z u.1).get!)

def opening (u : Entry) := gap u.1 u.2
def points (u : Entry) := [u,left u,right u] ++ opening u

def aligned (last : Entry) (atSite : Entry) : Shape → Bool
  | [] => toward atSite.1 last.1 == some (forward atSite) &&
          toward last.1 atSite.1 == some (backward last)
  | next::rest => toward atSite.1 next.1 == some (forward atSite) &&
                  toward next.1 atSite.1 == some next.2 && aligned last next rest

def entries := allSeats.flatMap fun x => directions.map fun j => (x,j)

def geometry : Bool :=
  entries.all fun u =>
    let n := (opening u).length
    decide ((points u).map Prod.fst).Nodup &&
    (1 ≤ n && n ≤ 3) && aligned (left u) (right u) (opening u)

variable {b : Board} {d : Catalogue} {x : Seat} {j : Nat} {u v w : Entry}
    {shape : Shape} {a e : Nat}

theorem entry_mem (x : Seat) (inside : j ∈ directions) : (x,j) ∈ entries :=
  List.mem_flatMap.mpr ⟨x,List.mem_finRange x,List.mem_map.mpr ⟨j,inside,rfl⟩⟩

theorem local_shape (geo : geometry = true) (mem : u ∈ entries) :
    ((points u).map Prod.fst).Nodup ∧ (1 ≤ (opening u).length ∧ (opening u).length ≤ 3) ∧
    aligned (left u) (right u) (opening u) = true := by
  simpa [and_assoc] using List.all_eq_true.mp geo u mem

def neighbours (d : Catalogue) (e : Nat) := d.screened[succEdge e]!.toList

-- The candidate list generator branches only on physically screened
-- mates, with a final check on the opposite end. Its omission of a
-- path needs a proof. The precomputed fan does not feed the generator.
def pathOK (d : Catalogue) (last atEdge : Nat) : List Nat → Prop
  | [] => predEdge last ∈ neighbours d atEdge
  | e::rest => e ∈ neighbours d atEdge ∧ pathOK d last e rest

theorem on_edge (ok : Contacts.Complete d b) (passed : test d = true)
    {x y : Seat} {i j : Nat} (f : toward x y = some i) (r : toward y x = some j) :
    side y (b y) j ∈ d.screened[side x (b x) i]!.toList := by
  have hit := fits ok passed x y (by simp [f])
  simpa only [fit,f,r,Array.contains_iff_mem,Array.mem_def] using hit

theorem reachable (ok : Contacts.Complete d b) (passed : test d = true)
    (oriented : aligned v w shape = true) :
    pathOK d (code b v) (code b w) (shape.map (code b)) := by
  induction shape generalizing w with
  | nil =>
    simp only [aligned,Bool.and_eq_true,beq_iff_eq] at oriented
    have good := on_edge ok passed oriented.1 oriented.2
    simp only [forward,backward,rightward,leftward] at good
    exact good
  | cons u us ih =>
    simp only [aligned,Bool.and_eq_true,beq_iff_eq] at oriented
    have good := on_edge ok passed oriented.1.1 oriented.1.2
    simp only [forward,rightward] at good
    exact ⟨good,ih oriented.2⟩

theorem distinct (ok : Contacts.Complete d b) (sites : (shape.map Prod.fst).Nodup) :
    ((shape.map (code b)).map (· / 3)).Nodup := by
  apply List.pairwise_map.mpr
  apply List.pairwise_map.mpr
  have different := List.pairwise_map.mp (List.nodup_iff_pairwise_ne.mp sites)
  apply List.Pairwise.imp _ different
  intro i j diff eq
  simp only [code,own] at eq
  exact diff (ok.unique _ _ eq)

def paths (d : Catalogue) (last atEdge : Nat) (accept : List Nat → Bool) : Nat → Bool
  | 0 => !(neighbours d atEdge).contains (predEdge last) || accept []
  | n+1 => (neighbours d atEdge).all fun e =>
      paths d last e (fun rest => accept (e::rest)) n

theorem includes_path {accept : List Nat → Bool} {xs : List Nat}
    (good : pathOK d a e xs) (checked : paths d a e accept xs.length = true) :
    accept xs = true := by
  induction xs generalizing e accept with
  | nil =>
    simp only [pathOK] at good
    simpa [paths,good] using checked
  | cons h t ih =>
    simp only [pathOK] at good
    simp only [List.length_cons,paths] at checked
    exact ih good.2 (List.all_eq_true.mp checked h good.1)

#print axioms reachable
#print axioms includes_path

end Gold.Ring
