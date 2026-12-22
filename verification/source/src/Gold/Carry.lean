import Gold.Stock

/- A child may only narrow the menus. The Safe invariant gives one
   ticket for its actual pose at each recorded seat, carrying every
   true row of every ancestor family. A bit only has meaning with
   respect to that particular list of families. -/
namespace Gold.Carry

abbrev Menus := Seat → List Pose
abbrev Entries := List (Seat × Offers)

def present (v : Menus) (b : Board) := ∀ x, b x ∈ v x

def retain (v : Menus) (e : Seat × Offers) : Offers :=
  e.2.filter fun t => decide (t.pose ∈ v e.1)

def collect (v : Menus) (es : Entries) (live : Nat) : Nat :=
  es.foldl (fun z e => z &&& combine (retain v e) Ticket.bits) live

def restrict (gs : Blocks) (live : Nat) (ts : Offers) : Offers :=
  ts.filter fun t => backed gs (t.bits &&& live)

variable {b : Board} {gs : Blocks} {v : Menus} {es : Entries} {s : Sheet}

def genuine (b : Board) (gs : Blocks) (es : Entries) :=
  ∀ e ∈ es, GoodAt b gs e.1 e.2

theorem saved (safe : Safe b gs s) (seats : List Seat) :
    genuine b gs (seats.map fun x => (x,s.atSeat x)) := by
  rintro e mem
  obtain ⟨x,_,rfl⟩ := List.mem_map.mp mem
  exact safe.tickets x

theorem retained (inc : present v b) {e : Seat × Offers}
    (good : GoodAt b gs e.1 e.2) : GoodAt b gs e.1 (retain v e) := by
  obtain ⟨t,m,eq,bits⟩ := good
  have live : t.pose ∈ v e.1 := eq.symm ▸ inc e.1
  exact ⟨t,List.mem_filter.mpr ⟨m,decide_eq_true live⟩,eq,bits⟩

theorem both {x y : Nat} (a : Complete b gs x) (c : Complete b gs y) :
    Complete b gs (x &&& y) := by
  intro i actual
  simp [Nat.testBit_and,a i actual,c i actual]

theorem collected (inc : present v b) (ok : genuine b gs es)
    {live : Nat} (good : Complete b gs live) : Complete b gs (collect v es live) := by
  induction es generalizing live with
  | nil => exact good
  | cons e rest ih =>
    obtain ⟨t,m,_,h⟩ := retained inc (ok e (by simp))
    exact ih (fun f hf => ok f (List.mem_cons_of_mem _ hf))
      (both good fun i truth => combine_bit.mpr ⟨t,m,h i truth⟩)

theorem cannot_reject (inc : present v b) (ok : genuine b gs es)
    (all : AllCovered b (bodies gs)) {live : Nat} (good : Complete b gs live) :
    backed gs (collect v es live) = true := backed_true all (collected inc ok good)

theorem projected (inc : present v b) (ok : genuine b gs es)
    (all : AllCovered b (bodies gs)) {live : Nat} (good : Complete b gs live)
    {e : Seat × Offers} (m : e ∈ es) :
    GoodAt b gs e.1 (restrict gs (collect v es live) (retain v e)) := by
  obtain ⟨t,inSet,eq,h⟩ := retained inc (ok e m)
  exact ⟨t,List.mem_filter.mpr ⟨inSet,backed_true all (both h (collected inc ok good))⟩,eq,h⟩

/- Two rows used by one completion must occur together on an available
   ticket at every recorded seat. Existence of a ticket for each row
   separately is weaker. -/
def common (v : Menus) (es : Entries) (i j : Nat) :=
  es.all fun e => (retain v e).any fun t => t.bits.testBit i && t.bits.testBit j

theorem paired (inc : present v b) (ok : genuine b gs es)
    {i j : Nat} (hi : TrueAt b gs i) (hj : TrueAt b gs j) :
    common v es i j = true := by
  apply List.all_eq_true.mpr
  intro e mem
  obtain ⟨t,m,_,z⟩ := retained inc (ok e mem)
  exact List.any_eq_true.mpr ⟨t,m,Bool.and_eq_true_iff.mpr ⟨z i hi,z j hj⟩⟩

def joint (v : Menus) (es : Entries) (gs : Blocks) (bits i : Nat) :=
  gs.all fun g => g.any fun r => bits.testBit r.1 && common v es i r.1

theorem joint_true (inc : present v b) (ok : genuine b gs es)
    (all : AllCovered b (bodies gs)) {bits i : Nat}
    (support : Complete b gs bits) (hi : TrueAt b gs i) : joint v es gs bits i = true := by
  apply List.all_eq_true.mpr
  intro g hg
  obtain ⟨j,r,m,h⟩ := choose_true all hg
  have hj : TrueAt b gs j := ⟨r,List.mem_flatten.mpr ⟨g,hg,m⟩,h⟩
  exact List.any_eq_true.mpr ⟨(j,r),m,Bool.and_eq_true_iff.mpr
    ⟨support j hj,paired inc ok hi hj⟩⟩

end Gold.Carry
#print axioms Gold.Carry.projected
#print axioms Gold.Carry.joint_true
