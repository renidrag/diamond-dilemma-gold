import Gold.Projection
import Gold.Triple

/- The extra test made when the experimental shared-contact solver
   considers a reply q at z to a provisional placement at y. Complete
   the other two neighbours of z together, honouring the current row.
   This is independent of the later projection of the actual domains. -/
namespace Gold.ReplyPair
open Projection

def arm (d : Catalogue) (v : Options) (r : Row)
    (z : Seat) (q t i : Nat) : List Pose :=
  let x := neighbour z i
  (neighbours d v freely z q t i).filter fun p =>
    joined [(x,p)] r && [0,1,2].all (adjacent d r z x p)

def works (d : Catalogue) (v : Options) (r : Row) (y z : Seat) (q : Pose) :=
  match toward z y with
  | none => true
  | some t =>
    let a := (t+1)%3
    let c := (t+2)%3
    let l := arm d v r z q t a
    let w := arm d v r z q t c
    l.any fun p => w.any fun k =>
      starAt d (claimed ((neighbour z a,p)::(neighbour z c,k)::r)) z q

def look (m : Snapshot) : Options := Vector.ofFn fun x => members m.dom[x.val]!

def extend (d : Catalogue) (m : Snapshot) : Facts :=
  let v := look m
  { facts d m with contact := fun r y z =>
     (contact d m r y z).map fun cs => cs.filter fun c => works d v r y z c.pose }

variable {d : Catalogue} {m : Snapshot} {b : Board} {r : Row} {v : Options}

theorem arm_covers (ok : Physical d b) (inc : includes v b) (hr : Holds b r)
    (z : Seat) (t i : Nat) : b (neighbour z i) ∈ arm d v r z (b z) t i := by
  have single : Holds b [(neighbour z i,b (neighbour z i))] :=
    add_actual (by simp [Holds]) _
  exact List.mem_filter.mpr ⟨neighbours_safe ok inc (fun _ _ => rfl) z t i,
    Bool.and_eq_true_iff.mpr ⟨joined_true ok single hr,actual_adjacent ok hr z _⟩⟩

theorem real_pair (ok : Physical d b) (inc : includes v b) (hr : Holds b r)
    (y z : Seat) : works d v r y z (b z) = true := by
  unfold works
  split
  · rfl
  · rename_i t _
    refine List.any_eq_true.mpr ⟨_,arm_covers ok inc hr z t ((t+1)%3),?_⟩
    refine List.any_eq_true.mpr ⟨_,arm_covers ok inc hr z t ((t+2)%3),?_⟩
    exact ok.stars _ (fun _ _ h => claimed_actual (add_actual (add_actual hr _) _) h) z

theorem real (ok : Physical d b) (start : Incoming m b) : Real (extend d m) b := by
  have orig := physical_real ok start
  have inc : includes (look m) b := by
    intro x
    simp only [look,Vector.getElem_ofFn]
    exact members_of_bit (start.allowed x)
  refine ⟨orig.unique,orig.present,?_,orig.openPaths⟩
  intro r y z cs hr hc
  change (contact d m r y z).map (fun xs => xs.filter fun c =>
    works d (look m) r y z c.pose) = some cs at hc
  cases h : contact d m r y z with
  | none => simp [h] at hc
  | some raw =>
    obtain ⟨c,mem,pose,corners⟩ := contact_actual ok start hr h
    simp only [h,Option.map_some,Option.some.injEq] at hc
    subst cs
    refine ⟨c,List.mem_filter.mpr ⟨mem,?_⟩,pose,corners⟩
    rw [pose]
    exact real_pair ok inc hr y z

theorem real_exclusion {edge : Link} {cs : List Certificate} {gs : Blocks}
    {steps : List Op} {out : Result} (ok : Physical d b)
    (start : Incoming m b) (seams : Seams edge b)
    (h : Triple.certify (extend d m) edge cs gs steps out = true) :
    b 28 ≠ 894 := Triple.certified (real ok start) seams h

end Gold.ReplyPair
#print axioms Gold.ReplyPair.real_exclusion
