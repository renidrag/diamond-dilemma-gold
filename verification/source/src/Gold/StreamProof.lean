import Gold.PairProof
/- The outgoing side of each neighbour is a geometric constant. Share
   one lookup vector for each hand and incoming-side combination. -/
namespace Gold.Geometric
open Compact Indexed CornerStar

structure Port where
  y : Seat
  s : Nat
  raw : Vector Nat 960

def port (x : Seat) (i : Nat) : Port :=
  let y := neighbour x i
  let j := (toward y x).get!
  let h := handBySeat y
  ⟨y,j, if hh : h < 2 then
    if hj : j < 3 then edgeTable[h][j]
    else Vector.ofFn (fun p => edge y p.val j)
    else Vector.ofFn (fun p => edge y p.val j)⟩

def grid : Vector (Vector Port 3) 160 :=
  Vector.ofFn fun x => Vector.ofFn fun i => port x i.val

@[inline] def exposed (w : Port) (p : Pose) :=
  if hp : p < 960 then w.raw[p] else edge w.y p w.s

theorem exposed_eq (x : Seat) (i p : Nat) :
    exposed (port x i) p = edge (neighbour x i) p (toward (neighbour x i) x).get! := by
  unfold port
  dsimp only
  split
  · split
    · rename_i h j
      by_cases hp : p < 960 <;> simp [exposed,hp] <;> simp [edge,small,h,j,hp]
    · by_cases hp : p < 960 <;> simp [exposed,hp]
  · by_cases hp : p < 960 <;> simp [exposed,hp]

@[inline] def atPort (a : Tables) (t : State) (w : Port) (v : Column) : Option Nat :=
  match look t w.y with
  | none => some v.width
  | some p =>
    let r := rank a v.side (exposed w p)
    if r == v.width then none else some r

theorem atPort_eq (a : Tables) (t : State) (x : Seat) (i : Fin 3) (v : Column) :
    atPort a t grid[x.val][i.val] v = coordinate a t x i.val v := by
  simp only [grid,Vector.getElem_ofFn,atPort,coordinate,exposed_eq]
  rfl

/- Widths and ranks are cached only for ordinary catalogue indices.
   Factor the escape branches out of the three hot coordinates. -/
@[noinline] def generalPort (a : Tables) (t : State) (w : Port) (v : Column) : Option Nat :=
  atPort a t w v

@[inline] def simplePort (a : Tables) (t : State) (w : Port) (v : Column) : Option Nat :=
  let n := t.bytes[w.y.val]!.toNat
  if n = 0 then some v.width
  else if n = 255 then generalPort a t w v
  else
    let p := 6*(n-1)+t.bytes[160+w.y.val]!.toNat
    if hp : p < 960 then
      if hs : v.side < 480 then
        let j := w.raw[p]
        if hj : j < 480 then
          let r := a.ranks[v.side][j]
          if r == v.width then none else some r
        else generalPort a t w v
      else generalPort a t w v
    else generalPort a t w v

@[csimp] theorem simplePort_eq : @atPort = @simplePort := by
  funext a t w v
  unfold simplePort
  dsimp only
  split
  · rename_i h; simp only [atPort,look,lookupPose,h,ite_true]
  split
  · rfl
  rename_i h hn
  split
  · rename_i hp
    split
    · rename_i hs
      split
      · rename_i hj
        simp only [atPort,look,lookupPose,h,hn,ite_false,exposed,hp,dite_true,
          rank,fetch,hs,hj]
      · rfl
    · rfl
  · rfl

#print axioms simplePort_eq

def star (a : Tables) (db : Cache) (t : State) (x : Seat) (p : Pose) :=
  let u := readPlan a.d db x p
  let r := grid[x]
  match atPort a t r[0] u.a with
  | none => false
  | some i =>
    match atPort a t r[1] u.b with
    | none => false
    | some j =>
      match atPort a t r[2] u.c with
      | none => false
      | some k =>
        (a.d.stars[p/6]![i*u.a.stride+j*u.b.stride+k*u.c.stride]!).testBit (bit x p)

theorem star_eq (a : Tables) (db : Cache) (t : State) (x : Seat) (p : Pose) :
    star a db t x p = CornerStar.starAt a db t x p := by
  simp only [star,CornerStar.starAt]
  erw [atPort_eq a t x 0,atPort_eq a t x 1,atPort_eq a t x 2]
  rfl

/- Borrow a resident plan on the bounded path. Keep the general case intact
   for an out-of-range pose or an unrecognised hand. -/
def scanPlan (a : @& Tables) (t : @& State) (x : Seat) (p : Pose) (u : @& Plan) :=
  let r := grid[x]
  match atPort a t r[0] u.a with
  | none => false
  | some i =>
    match atPort a t r[1] u.b with
    | none => false
    | some j =>
      match atPort a t r[2] u.c with
      | none => false
      | some k =>
        (a.d.stars[p/6]![i*u.a.stride+j*u.b.stride+k*u.c.stride]!).testBit (bit x p)

/- Guard the size once for the six possible byte reads in a star.
   On short buffers, use exactly the old port semantics. -/
@[inline] def checkedPort (a : Tables) (t : State) (ok : 320 ≤ t.bytes.size)
    (w : Port) (v : Column) : Option Nat :=
  have h := w.y.isLt
  let n := (t.bytes[w.y.val]'(by omega)).toNat
  if n = 0 then some v.width
  else if n = 255 then generalPort a t w v
  else
    let p := 6*(n-1)+(t.bytes[160+w.y.val]'(by omega)).toNat
    if hp : p < 960 then
      if hs : v.side < 480 then
        let j := w.raw[p]
        if hj : j < 480 then
          let r := a.ranks[v.side][j]
          if r == v.width then none else some r
        else generalPort a t w v
      else generalPort a t w v
    else generalPort a t w v

theorem checkedPort_eq (a : Tables) (t : State) (ok : 320 ≤ t.bytes.size)
    (w : Port) (v : Column) :
    checkedPort a t ok w v = atPort a t w v := by
  have h := w.y.isLt
  rw [simplePort_eq]
  simp only [checkedPort,simplePort,
    getElem!_pos t.bytes w.y.val (by omega),
    getElem!_pos t.bytes (160+w.y.val) (by omega)]

/- The fast case uses the public size tests below. The additions and
   products cannot wrap. Arbitrarily large inputs use the original sum. -/
@[inline] def offset (i j k x y z : Nat) : Nat :=
  if i < 1024 && j < 1024 && k < 1024 &&
      x < 1048576 && y < 1048576 && z < 1048576 then
    (UInt32.ofNat i * UInt32.ofNat x + UInt32.ofNat j * UInt32.ofNat y +
      UInt32.ofNat k * UInt32.ofNat z).toNat
  else i*x+j*y+k*z

theorem offset_eq (i j k x y z : Nat) :
    offset i j k x y z = i*x+j*y+k*z := by
  unfold offset
  simp only [Bool.and_eq_true,decide_eq_true_eq]
  split
  · rename_i h
    rcases h with ⟨⟨⟨⟨⟨hi,hj⟩,hk⟩,hx⟩,hy⟩,hz⟩
    have small (p q : Nat) (hp : p < 1024) (hq : q < 1048576) : p*q < 1073741824 :=
      Nat.mul_lt_mul_of_lt_of_lt hp hq
    have a := small i x hi hx
    have b := small j y hj hy
    have c := small k z hk hz
    simp only [UInt32.toNat_add,UInt32.toNat_mul,UInt32.toNat_ofNat']
    change (((i%4294967296)*(x%4294967296)%4294967296 +
              (j%4294967296)*(y%4294967296)%4294967296)%4294967296 +
              (k%4294967296)*(z%4294967296)%4294967296)%4294967296 = _
    rw [Nat.mod_eq_of_lt (show i < 4294967296 by omega),
      Nat.mod_eq_of_lt (show j < 4294967296 by omega),
      Nat.mod_eq_of_lt (show k < 4294967296 by omega),
      Nat.mod_eq_of_lt (show x < 4294967296 by omega),
      Nat.mod_eq_of_lt (show y < 4294967296 by omega),
      Nat.mod_eq_of_lt (show z < 4294967296 by omega)]
    omega
  · rfl

#print axioms offset_eq

def checkedScan (a : @& Tables) (t : @& State) (ok : 320 ≤ t.bytes.size)
    (x : Seat) (p : Pose) (u : @& Plan) :=
  let r := grid[x]
  match checkedPort a t ok r[0] u.a with
  | none => false
  | some i =>
    match checkedPort a t ok r[1] u.b with
    | none => false
    | some j =>
      match checkedPort a t ok r[2] u.c with
      | none => false
      | some k =>
        (a.d.stars[p/6]![offset i j k u.a.stride u.b.stride u.c.stride]!).testBit (bit x p)

def guarded (a : Tables) (t : State) (x : Seat) (p : Pose) (u : Plan) :=
  if ok : 320 ≤ t.bytes.size then checkedScan a t ok x p u
  else scanPlan a t x p u

@[csimp] theorem guarded_eq : @scanPlan = @guarded := by
  funext a t x p u
  unfold guarded
  split
  · simp only [checkedScan,offset_eq,checkedPort_eq,scanPlan]
  · rfl

#print axioms guarded_eq

@[inline] def resident (a : Tables) (db : Cache) (t : State) (x : Seat) (p : Pose) :=
  let h := handBySeat x
  if hi : h < 2 then
    if hp : p < 960 then scanPlan a t x p db[h][p]
    else scanPlan a t x p (form a.d h p)
  else scanPlan a t x p (form a.d h p)

@[csimp] theorem resident_eq : @star = @resident := by
  funext a db t x p
  by_cases h : handBySeat x < 2 <;> by_cases hp : p < 960 <;>
    simp only [star, readPlan, resident, h, hp, dite_true, dite_false, scanPlan]
#print axioms resident_eq

@[inline] def aroundPort (a : Tables) (db : Cache) (t u : State) (x : Seat) (i : Nat) :=
  let y := neighbour x i
  match look t y with
  | none => true
  | some p => star a db u y p

def localTest (a : Tables) (db : Cache) (t u : State) (v : Lit) :=
  star a db u v.1 v.2 && (aroundPort a db t u v.1 0 &&
    (aroundPort a db t u v.1 1 && aroundPort a db t u v.1 2))

def boundaryFirst (a : Tables) (db : Cache) (t u : State) (v : Lit) :=
  (aroundPort a db t u v.1 0 && (aroundPort a db t u v.1 1 && aroundPort a db t u v.1 2))
    && star a db u v.1 v.2

@[csimp] theorem boundaryFirst_eq : @localTest = @boundaryFirst := by
  funext a db t u v
  exact Bool.and_comm .. 

#print axioms boundaryFirst_eq

theorem local_eq (a : Tables) (db : Cache) (t u : State) :
    localTest a db t u = CornerOnce.once a db t u := by
  funext v
  simp only [localTest,CornerOnce.once,aroundPort,CornerOnce.outer,star_eq]
  rfl

theorem single_eq (a : Tables) (db : Cache) (t : State) :
    localTest a db t t = CornerStar.testStars a db t := by
  funext v
  simp only [localTest,CornerStar.testStars,aroundPort,CornerStar.around,star_eq]
  rfl

/- Corner rows have at most three new seats. Avoid the intermediate
   reverse for foldr and the general-purpose list loops in those cases. -/
def finish (a : Tables) (db : Cache) (q : Query) (t : State) : Row → Option State
  | [] => some t
  | [x] =>
    if Compact.permits q x then
      let u := Indexed.insert x t
      if localTest a db t u x then some u else none
    else none
  | [x,y] =>
    if compatible x y && (Compact.permits q x && Compact.permits q y) then
      let u := Indexed.insert x (Indexed.insert y t)
      if localTest a db t u x && localTest a db t u y then some u else none
    else none
  | [x,y,z] =>
    if ((compatible x y && compatible x z) && compatible y z) &&
        (Compact.permits q x && (Compact.permits q y && Compact.permits q z)) then
      let u := Indexed.insert x (Indexed.insert y (Indexed.insert z t))
      if localTest a db t u x && (localTest a db t u y && localTest a db t u z) then some u else none
    else none
  | s => CornerOnce.finish a db q t s

theorem finish_eq (a : Tables) (db : Cache) (q : Query) (t : State) (s : Row) :
    finish a db q t s = CornerOnce.finish a db q t s := by
  match s with
  | [] | [_] | [_,_] | [_,_,_] =>
    simp only [finish,CornerOnce.finish,local_eq,together,List.all_cons,List.all_nil,
      Bool.and_true,Bool.true_and,prepend,List.foldr_cons,List.foldr_nil,ite_true]
  | _::_::_::_::_ => rfl

/- Most proposals that fail a star test will never need a materialised state.
   The function below reads through a single edit to a full-sized state.
   No assumption is made about its contents or the pose. -/
@[inline] def readEdit (t : State) (x : Seat) (p : Pose) (y : Seat) :=
  if x = y then some p else look t y

theorem readEdit_eq (t : State) (ok : t.bytes.size = 480) (x : Seat) (p : Pose) (y : Seat) :
    readEdit t x p y = look (Indexed.insert (x,p) t) y := by
  exact (look_put t.bytes t.row x y p ok).symm

@[inline] def editPort (a : Tables) (t : State) (x : Seat) (p : Pose) (w : Port) (v : Column) :=
  match readEdit t x p w.y with
  | none => some v.width
  | some z =>
    let r := rank a v.side (exposed w z)
    if r == v.width then none else some r

theorem editPort_eq (a : Tables) (t : State) (ok : t.bytes.size = 480)
    (x : Seat) (p : Pose) (w : Port) (v : Column) :
    editPort a t x p w v = atPort a (Indexed.insert (x,p) t) w v := by
  simp only [editPort,readEdit_eq t ok,atPort]

def editScan (a : @& Tables) (t : @& State) (x : Seat) (p : Pose)
    (y : Seat) (z : Pose) (u : @& Plan) :=
  let r := grid[y]
  match editPort a t x p r[0] u.a with
  | none => false
  | some i =>
    match editPort a t x p r[1] u.b with
    | none => false
    | some j =>
      match editPort a t x p r[2] u.c with
      | none => false
      | some k =>
        (a.d.stars[z/6]![offset i j k u.a.stride u.b.stride u.c.stride]!).testBit (bit y z)

@[inline] def editStar (a : Tables) (db : Cache) (t : State)
    (x : Seat) (p : Pose) (y : Seat) (z : Pose) :=
  editScan a t x p y z (readPlan a.d db y z)

theorem editStar_eq (a : Tables) (db : Cache) (t : State) (ok : t.bytes.size = 480)
    (x : Seat) (p : Pose) (y : Seat) (z : Pose) :
    editStar a db t x p y z = star a db (Indexed.insert (x,p) t) y z := by
  simp only [editStar,editScan,editPort_eq a t ok,offset_eq,star]

@[inline] def editNeighbour (a : Tables) (db : Cache) (t : State)
    (x : Seat) (p : Pose) (i : Nat) :=
  let y := neighbour x i
  match readEdit t x p y with
  | none => true
  | some z => editStar a db t x p y z

theorem editNeighbour_eq (a : Tables) (db : Cache) (t : State) (ok : t.bytes.size = 480)
    (x : Seat) (p : Pose) (i : Nat) :
    editNeighbour a db t x p i =
      aroundPort a db (Indexed.insert (x,p) t) (Indexed.insert (x,p) t) x i := by
  simp only [editNeighbour,readEdit_eq t ok,editStar_eq a db t ok,aroundPort]

def editSurround (a : Tables) (db : Cache) (t : State) (x : Seat) (p : Pose) :=
  editNeighbour a db t x p 0 && (editNeighbour a db t x p 1 && editNeighbour a db t x p 2)

#print axioms editNeighbour_eq

/- Fix a star and a single variable seat x. A port on this star contributes
   a constant, an immediate refusal or a single function of the new pose.
   Compute the constants once for all the poses under comparison. -/
inductive Term where
  | fixed (n : Nat)
  | denied
  | change (w : Port) (v : Column)

def conditionPort (a : Tables) (t : State) (x : Seat) (w : Port) (v : Column) :=
  if x = w.y then Term.change w v
  else match atPort a t w v with
    | some i => Term.fixed (i*v.stride)
    | none => Term.denied

@[inline] def variableValue (a : Tables) (p : Pose) (w : Port) (v : Column) :=
  let r := rank a v.side (exposed w p)
  if r == v.width then none else some (r*v.stride)

@[inline] def payload (a : Tables) (p : Pose) : Term → Option Nat
  | .denied => none
  | .fixed n => some n
  | .change w v => variableValue a p w v

theorem conditionPort_eq (a : Tables) (t : State) (x : Seat) (p : Pose)
    (w : Port) (v : Column) :
    payload a p (conditionPort a t x w v) =
      (editPort a t x p w v).map (fun n => n*v.stride) := by
  by_cases h : x = w.y
  · simp only [conditionPort,h,ite_true,payload,variableValue,editPort,readEdit]
    split <;> rfl
  · simp only [conditionPort,h,ite_false,editPort,readEdit,atPort]
    cases look t w.y with
    | none => rfl
    | some q =>
      simp only
      cases hq : (rank a v.side (exposed w q) == v.width) <;> rfl

inductive TestStar where
  | empty
  | special (i : Nat)
  | single (rows : Array Nat) (b n : Nat) (w : Port) (v : Column)
  | mixed (rows : Array Nat) (b : Nat) (a c d : Term)

def collapse (rows : Array Nat) (b : Nat) (u v w : Term) :=
  match u,v,w with
  | .change h c,.fixed j,.fixed k => TestStar.single rows b (j+k) h c
  | .fixed j,.change h c,.fixed k => TestStar.single rows b (j+k) h c
  | .fixed j,.fixed k,.change h c => TestStar.single rows b (j+k) h c
  | _,_,_ => TestStar.mixed rows b u v w

def resultAt (rows : Array Nat) (b : Nat) (i j k : Option Nat) :=
  match i,j,k with
  | some r,some s,some z => (rows[r+s+z]!).testBit b
  | _,_,_ => false

def testAt (a : @& Tables) (db : @& Cache) (t : @& State) (x : Seat) (p : Pose)
    (s : @& TestStar) :=
  match s with
  | .empty => true
  | .special i => editNeighbour a db t x p i
  | .single rows b n w v =>
    match variableValue a p w v with
    | none => false
    | some j => (rows[n+j]!).testBit b
  | .mixed rows b u v w => resultAt rows b (payload a p u) (payload a p v) (payload a p w)

theorem collapse_eq (a : Tables) (db : Cache) (t : State) (x : Seat) (p : Pose)
    (rows : Array Nat) (b : Nat) (u v w : Term) :
    testAt a db t x p (collapse rows b u v w) =
      resultAt rows b (payload a p u) (payload a p v) (payload a p w) := by
  unfold collapse
  split
  · rename_i h c j k
    simp only [testAt,payload]
    cases variableValue a p h c <;> simp [resultAt,Nat.add_comm,Nat.add_left_comm]
  · rename_i j h c k
    simp only [testAt,payload]
    cases variableValue a p h c <;> simp [resultAt,Nat.add_comm,Nat.add_left_comm]
  · rename_i j k h c
    simp only [testAt,payload]
    cases variableValue a p h c <;> rfl
  · rfl

def condition (a : Tables) (db : Cache) (t : State) (x : Seat) (i : Nat) :=
  let y := neighbour x i
  if x = y then TestStar.special i
  else match look t y with
    | none => TestStar.empty
    | some z =>
      let u := readPlan a.d db y z
      let r := grid[y]
      collapse (a.d.stars.getD (z/6) default) (bit y z)
        (conditionPort a t x r[0] u.a) (conditionPort a t x r[1] u.b) (conditionPort a t x r[2] u.c)

theorem fixedSum (rows : Array Nat) (b : Nat) (u v w : Option Nat) (s t r : Nat) :
    resultAt rows b (u.map (fun n => n*s)) (v.map (fun n => n*t)) (w.map (fun n => n*r)) =
      match u with
      | none => false
      | some i => match v with
        | none => false
        | some j => match w with
          | none => false
          | some k => (rows[i*s+j*t+k*r]!).testBit b := by
  cases u <;> cases v <;> cases w <;> rfl

theorem condition_eq (a : Tables) (db : Cache) (t : State) (x : Seat) (p : Pose) (i : Nat) :
    testAt a db t x p (condition a db t x i) = editNeighbour a db t x p i := by
  by_cases h : x = neighbour x i
  · unfold condition
    dsimp only
    split
    · rfl
    · contradiction
  · simp only [condition,h,ite_false,editNeighbour,readEdit]
    cases look t (neighbour x i) with
    | none => rfl
    | some z =>
      simp only [collapse_eq,conditionPort_eq,fixedSum,editStar,editScan,offset_eq,Array.getElem!_eq_getD]
#print axioms condition_eq

end Gold.Geometric
/- Store the three byte offsets for a full corner path. Keep the exact
   short-path and out-of-range behavior of the general decoder. -/
namespace Gold.FanRead
open Compact Indexed CornerGate CornerSparse CornerRoute
open CornerReader (Callback)
open CornerStar (Cache)

inductive Entry where
  | ordinary (p : Path)
  | full (a b c i j k : Nat)

def pack : Path → Entry
  | a::b::c::tail =>
    if a/3 < 160 ∧ b/3 < 160 ∧ c/3 < 160 then
      .full a b c (320+a/3) (320+b/3) (320+c/3)
    else .ordinary (a::b::c::tail)
  | p => .ordinary p

@[inline] def allow (t : State) (s : Slot) (e offset : Nat) :=
  match s with
  | .vacant _ _ => !(t.bytes[offset]! == 1)
  | .fixed v => e == v
  | .impossible => false

theorem allow_eq (t : State) (s : Slot) (e : Nat) (h : e/3 < 160) :
    allow t s e (320+e/3) = CornerFlat.permitted t s e := by
  cases s <;> simp [allow,CornerFlat.permitted,free,spent,h]

/- Test a fixed far end first. In all cases preserve the placement order,
   including the order of the alternatives handed to the callback. -/
@[inline] def screen (t : State) (x y z : Slot) (a b c i j k : Nat) :=
  match z with
  | .fixed e => (c == e) && (allow t x a i && allow t y b j)
  | _ => allow t x a i && (allow t y b j && allow t z c k)

theorem screen_eq (t : State) (x y z : Slot) (a b c i j k : Nat) :
    screen t x y z a b c i j k =
    (allow t x a i && (allow t y b j && allow t z c k)) := by
  cases z <;> simp only [screen,allow] <;> simp [Bool.and_comm,Bool.and_left_comm]

#print axioms screen_eq

@[inline] def decode (t : State) (x y z : Slot) : Entry → Option Row
  | .ordinary p => CornerFlat.three t x y z p
  | .full a b c i j k =>
    if screen t x y z a b c i j k then
      some (CornerFlat.place x a (CornerFlat.place y b (CornerFlat.place z c [])))
    else none

theorem decode_eq (t : State) (x y z : Slot) (p : Path) :
    decode t x y z (pack p) = CornerFlat.three t x y z p := by
  match p with
  | [] | [_] | [_,_] => rfl
  | a::b::c::tail =>
    rw [pack]
    split
    · rename_i h
      rw [decode,CornerFlat.three,screen_eq,allow_eq t x a h.1,allow_eq t y b h.2.1,allow_eq t z c h.2.2]
    · rfl

/- The common vacancy patterns can be handled without an intermediate
   list. Both short finishing functions are definitionally equal to the
   corresponding branches of Geometric.finish on arbitrary inputs. -/
open Geometric (localTest)

/- Install the shortened path in one state constructor. The list and
   bytes are definitionally identical to successive Indexed.insert calls.
   In particular the last assigned tile and all escape cases are unchanged. -/
@[inline] def batchTwo (t : State) (x y : Lit) : State :=
  ⟨x::y::t.row, Indexed.put (Indexed.put t.bytes y.1 y.2) x.1 x.2⟩

@[inline] def batchThree (t : State) (x y z : Lit) : State :=
  ⟨x::y::z::t.row, Indexed.put (Indexed.put (Indexed.put t.bytes z.1 z.2) y.1 y.2) x.1 x.2⟩

theorem batchTwo_eq (t : State) (x y : Lit) :
    batchTwo t x y = Indexed.insert x (Indexed.insert y t) := rfl
theorem batchThree_eq (t : State) (x y z : Lit) :
    batchThree t x y z = Indexed.insert x (Indexed.insert y (Indexed.insert z t)) := rfl
#print axioms batchTwo_eq
#print axioms batchThree_eq

def twoSteps (a : Tables) (db : Cache) (q : Query) (t : State) (x y : Lit) :=
  if compatible x y && (Compact.permits q x && Compact.permits q y) then
    let u := batchTwo t x y
    if localTest a db t u x && localTest a db t u y then some u else none
  else none

def threeSteps (a : Tables) (db : Cache) (q : Query) (t : State) (x y z : Lit) :=
  if ((compatible x y && compatible x z) && compatible y z) &&
      (Compact.permits q x && (Compact.permits q y && Compact.permits q z)) then
    let u := batchThree t x y z
    if localTest a db t u x && (localTest a db t u y && localTest a db t u z) then some u else none
  else none

def install (a : Tables) (db : Cache) (q : Query) (t : State)
    (x y z : Slot) (e g h : Nat) :=
  match x,y,z with
  | .vacant r i,.vacant s j,.vacant v k =>
    threeSteps a db q t (r,orient r i e) (s,orient s j g) (v,orient v k h)
  | .vacant r i,.vacant s j,_ =>
    twoSteps a db q t (r,orient r i e) (s,orient s j g)
  | _,.vacant s j,.vacant v k =>
    twoSteps a db q t (s,orient s j g) (v,orient v k h)
  | _,_,_ =>
    Geometric.finish a db q t (CornerFlat.place x e (CornerFlat.place y g (CornerFlat.place z h [])))

theorem install_eq (a : Tables) (db : Cache) (q : Query) (t : State)
    (x y z : Slot) (e g h : Nat) :
    install a db q t x y z e g h =
      Geometric.finish a db q t (CornerFlat.place x e (CornerFlat.place y g (CornerFlat.place z h []))) := by
  cases x <;> cases y <;> cases z <;> rfl

@[noinline] def ordinaryInstall (a : Tables) (db : Cache) (q : Query) (t : State)
    (x y z : Slot) (p : Path) :=
  match CornerFlat.three t x y z p with
  | none => none
  | some r => Geometric.finish a db q t r

@[inline] def directly (a : Tables) (db : Cache) (q : Query) (t : State)
    (x y z : Slot) : Entry → Option State
  | .ordinary p => ordinaryInstall a db q t x y z p
  | .full e g h i j k =>
    if screen t x y z e g h i j k then
      install a db q t x y z e g h
    else none

theorem directly_eq (a : Tables) (db : Cache) (q : Query) (t : State)
    (x y z : Slot) (p : Entry) :
    directly a db q t x y z p =
      match decode t x y z p with
      | none => none
      | some r => Geometric.finish a db q t r := by
  cases p with
  | ordinary => rfl
  | full =>
    simp only [directly,decode,install_eq]
    split <;> rfl

#print axioms directly_eq

/- Six small integers fit in twelve payload bytes. The slow cell retains
   the original value for all other inputs. The equality below holds for
   every Entry, including values that pack never constructs. -/
inductive Cells where
  | nil
  | slow (p : Entry) (next : Cells)
  | full (a b c i j k : UInt16) (next : Cells)

@[inline] def cons : Entry → Cells → Cells
  | .ordinary p, cs => .slow (.ordinary p) cs
  | .full a b c i j k, cs =>
    if a < 65536 ∧ b < 65536 ∧ c < 65536 ∧ i < 65536 ∧ j < 65536 ∧ k < 65536 then
      .full (UInt16.ofNat a) (UInt16.ofNat b) (UInt16.ofNat c)
        (UInt16.ofNat i) (UInt16.ofNat j) (UInt16.ofNat k) cs
    else .slow (.full a b c i j k) cs

def gather : Paths → Cells
  | [] => .nil
  | p::ps => cons (pack p) (gather ps)

@[inline] def attemptOne (a : Tables) (db : Cache) (q : Query) (t : State)
    (x y z : Slot) (p : Entry) :=
  directly a db q t x y z p

def follow (a : Tables) (db : Cache) (q : Query) (t : State)
    (x y z : Slot) (f : Callback) : Cells → Nat → Nat
  | .nil,k => k
  | .slow p ps,k =>
    match attemptOne a db q t x y z p with
    | none => follow a db q t x y z f ps k
    | some state =>
      let j := f state k
      if j == 0 then 0 else follow a db q t x y z f ps j
  | .full e g h i r s ps,k =>
    match attemptOne a db q t x y z (.full e.toNat g.toNat h.toNat i.toNat r.toNat s.toNat) with
    | none => follow a db q t x y z f ps k
    | some state =>
      let j := f state k
      if j == 0 then 0 else follow a db q t x y z f ps j

theorem follow_cons (a : Tables) (db : Cache) (q : Query) (t : State)
    (x y z : Slot) (f : Callback) (p : Entry) (ps : Cells) (k : Nat) :
    follow a db q t x y z f (cons p ps) k =
    match attemptOne a db q t x y z p with
    | none => follow a db q t x y z f ps k
    | some state =>
      let j := f state k
      if j == 0 then 0 else follow a db q t x y z f ps j := by
  cases p with
  | ordinary p => rfl
  | full a b c i r s =>
    simp only [cons]
    split
    · rename_i h
      obtain ⟨ha,hb,hc,hi,hr,hs⟩ := h
      simp only [follow,UInt16.toNat_ofNat_of_lt' ha,UInt16.toNat_ofNat_of_lt' hb,
        UInt16.toNat_ofNat_of_lt' hc,UInt16.toNat_ofNat_of_lt' hi,
        UInt16.toNat_ofNat_of_lt' hr,UInt16.toNat_ofNat_of_lt' hs]
    · rfl

theorem follow_eq (a : Tables) (db : Cache) (q : Query) (t : State)
    (x y z : Slot) (f : Callback) (ps : Paths) (k : Nat) :
    follow a db q t x y z f (gather ps) k = CornerOnce.run a db q t x y z f ps k := by
  induction ps generalizing k with
  | nil => rfl
  | cons p ps ih =>
    simp only [gather,follow_cons,attemptOne,directly_eq,decode_eq,Geometric.finish_eq,CornerOnce.run,ih]
    rfl

#print axioms follow_eq

abbrev Block := Array (Option Cells)
abbrev Store := Array Block
def convert (p : Option Paths) := p.map gather
def makeStore (d : Catalogue) : Store :=
  d.fans.map (Array.map convert)

theorem get_eq (d : Catalogue) (b k : Nat) :
    (makeStore d)[b]![k]! = convert (d.fans[b]![k]!) := by
  simp only [makeStore,Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?,Array.getElem?_map]
  cases d.fans[b]? with
  | none => rfl
  | some bs =>
    simp only [Option.map_some,Option.getD_some,Array.getElem?_map]
    cases bs[k]? <;> rfl

@[inline] def read (a : Tables) (g : Store) (r : Route) (p u v : Pose) :=
  let e := edge r.center p r.first
  let b := edge r.center p r.second
  let i := rank a e (edge r.left u r.towardL)
  let h := rank a b (edge r.right v r.towardR)
  if i ≥ a.d.mates[e]!.size || h ≥ a.d.mates[b]!.size then none
  else g[r.offset+e]![i*a.d.mates[b]!.size+h]!

theorem read_eq (a : Tables) (r : Route) (p u v : Pose) :
    read a (makeStore a.d) r p u v = convert (CornerRoute.read a r p u v) := by
  simp only [read,CornerRoute.read,CornerRoute.pull,get_eq]
  split <;> rfl

def handle (a : Tables) (db : Cache) (g : Store) (q : Query) (t : State)
    (x : Seat) (j : Nat) (f : Callback) (k : Nat) :=
  let r := CornerRoute.get x j
  match r.path with
  | [l,m,n] =>
    match look t x,look t r.left,look t r.right with
    | some p,some u,some v =>
      match read a g r p u v with
      | none => 0
      | some ps => follow a db q t (prepareSlot t l) (prepareSlot t m) (prepareSlot t n) f ps k
    | _,_,_ => 0
  | _ => CornerOnce.handle a db q t x j f k

theorem handle_eq (a : Tables) (db : Cache) (q : Query) (t : State) :
    handle a db (makeStore a.d) q t = CornerOnce.handle a db q t := by
  funext x j f k
  simp only [handle]
  split
  · rename_i l m n h
    simp only [CornerOnce.handle,read_eq,h,CornerOnce.batch,convert]
    cases look t x <;> cases look t (CornerRoute.get x j).left <;>
      cases look t (CornerRoute.get x j).right <;> try rfl
    rename_i p u v
    cases hps : CornerRoute.read a (CornerRoute.get x j) p u v <;>
      simp only [hps,Option.map_some,Option.map_none,follow_eq] <;> rfl
  · rfl

def make (d : Catalogue) : CornerChecked.Reader d :=
  let a := Indexed.prepare d
  ⟨a,rfl,handle a (CornerStar.cache d) (makeStore a.d),by
    intro q t ht
    rw [handle_eq]
    exact (CornerOnce.make d).valid q t ht⟩

#print axioms handle_eq
end Gold.FanRead

/- Move the edge ordering before inventory elimination. Tied edges
   on a fixed oriented seat identify the same pose, even on a
   hypothetical catalogue with repeated entries. -/
namespace Gold.StreamCheck
open Compact Indexed
open CornerReader (Callback)
open PairCheck (demand Request Orders)

def before (x : Seat) (p q : Pose) : Bool :=
  decide (edge x p 0 ≤ edge x q 0)

theorem trans (x : Seat) (p q r : Pose) :
    before x p q → before x q r → before x p r := by
  simp only [before,decide_eq_true_eq]; exact Nat.le_trans

theorem total (x : Seat) (p q : Pose) :
    before x p q || before x q p := by
  simp [before]; omega

theorem same_turn (i j t : Nat) (h : PairCheck.step i t = PairCheck.step j t) : i = j := by
  unfold PairCheck.step at h
  omega

theorem no_tie (d : Catalogue) (x : Seat) (k i : Nat) (p q : Pose)
    (hp : p ∈ choices (prepare d) x k i) (hq : q ∈ choices (prepare d) x k i)
    (le : before x p q) (ge : before x q p) : p = q := by
  simp only [choices_eq,←orient_eq] at hp hq
  obtain ⟨a,_,rfl⟩ := List.mem_map.mp hp
  obtain ⟨b,_,rfl⟩ := List.mem_map.mp hq
  simp only [before,decide_eq_true_eq,PairCheck.step_eq] at le ge
  exact congrArg _ (same_turn a b _ (Nat.le_antisymm le ge))

theorem ordered_filter (d : Catalogue) (x : Seat) (k i : Nat) (f : Pose → Bool) :
    ((choices (prepare d) x k i).mergeSort (before x)).filter f =
      ((choices (prepare d) x k i).filter f).mergeSort (before x) := by
  refine List.Perm.eq_of_pairwise (le := fun a b => before x a b = true) ?_
    (List.Pairwise.filter f (List.pairwise_mergeSort (trans x) (total x) _))
    (List.pairwise_mergeSort (trans x) (total x) _)
    (((List.mergeSort_perm _ (before x)).filter f).trans (List.mergeSort_perm _ (before x)).symm)
  intro a b ha hb
  exact no_tie d x k i a b (List.mem_mergeSort.mp (List.mem_filter.mp ha).1)
    (List.mem_filter.mp (List.mem_mergeSort.mp hb)).1

def sortedWith (d : Catalogue) (h k i : Nat) :=
  (translated d h k i).mergeSort (fun a b => decide (rawEdge h 0 a ≤ rawEdge h 0 b))

def sortedTable (d : Catalogue) : ContactsTable :=
  Vector.ofFn fun h => Vector.ofFn fun k => Vector.ofFn fun i =>
    sortedWith d h.val k.val i.val

@[inline] def sortedAt (d : Catalogue) (tab : ContactsTable) (x : Seat) (k i : Nat) :=
  let h := handBySeat x
  if a : h < 2 then
    if b : k < 3 then
      if c : i < 480 then tab[h][k][i] else sortedWith d h k i
    else sortedWith d h k i
  else sortedWith d h k i

theorem sortedAt_eq (d : Catalogue) (x : Seat) (k i : Nat) :
    sortedAt d (sortedTable d) x k i = (choices (prepare d) x k i).mergeSort (before x) := by
  have e : before x = fun a b => decide (rawEdge (handBySeat x) 0 a ≤ rawEdge (handBySeat x) 0 b) := by
    funext a b
    simp only [before,edge,edgeTable,small_eq]
  have hx : handBySeat x < 2 := by rw [←handBySeat_eq]; exact Nat.mod_lt _ (by decide)
  by_cases b : k < 3 <;> by_cases c : i < 480 <;>
    simp [sortedAt,choices,sortedWith,sortedTable,prepare,contacts,e,hx,b,c]

/- The location, side and far edge of each contact are fixed across
   every possible tile on a given seat. Resolve all three only once. -/
inductive Test where
  | openSide
  | blocked
  | matchEdge (i e : Nat)
  deriving DecidableEq

@[inline] def probe (t : State) (x : Seat) (j : Nat) :=
  let y := neighbour x j
  match look t y with
  | none => Test.openSide
  | some p =>
    match toward x y, toward y x with
    | some i,some k => Test.matchEdge i (edge y p k)
    | _,_ => Test.blocked

@[inline] def passes (a : Tables) (x : Seat) (p : Pose) : Test → Bool
  | .openSide => true
  | .blocked => false
  | .matchEdge i e => pair a (edge x p i) e

theorem passes_eq (a : Tables) (t : State) (x : Seat) (j : Nat) (p : Pose) :
    passes a x p (probe t x j) =
      (match look t (neighbour x j) with
      | none => true
      | some q => fastFit a x p (neighbour x j) q) := by
  simp only [probe,fastFit]
  cases look t (neighbour x j) <;> cases toward x (neighbour x j) <;>
    cases toward (neighbour x j) x <;> rfl

def clip (a : Tables) (t : State) (x : Seat) : List Pose → List Pose
  | [] => []
  | [p] => if clean a t x p then [p] else []
  | ps =>
    let u := probe t x 0
    let v := probe t x 1
    let w := probe t x 2
    ps.filter fun p => can t (x,p) &&
      (passes a x p u && (passes a x p v && passes a x p w))

theorem clip_eq (a : Tables) (t : State) (x : Seat) (ps : List Pose) :
    clip a t x ps = ps.filter (clean a t x) := by
  match ps with
  | [] => rfl
  | [p] => simp only [clip,List.filter_cons,List.filter_nil]
  | p::q::rs =>
    rw [clip]
    case x_2 => simp
    case x_3 => simp
    refine congrArg (fun f => List.filter f (p::q::rs)) ?_
    funext z
    simp only [passes_eq,clean,List.all_cons,List.all_nil,Bool.and_true]
    rfl

@[inline] def narrower (a : Tables) (db : Orders) (t : State) (x : Seat)
    (r b : Request) :=
  let xs := PairCheck.query a db (PairCheck.turn x r.1 b.1) r.2 b.2
  clip a t x (xs.map (orient x r.1))

theorem narrower_eq (a : Tables) (db : Orders) (t : State) (x : Seat)
    (r b : Request) : narrower a db t x r b = PairCheck.narrowed a db t x r b := by
  rw [narrower,clip_eq]; rfl

@[inline] def candidates (a : Tables) (tab : ContactsTable) (db : Orders)
    (t : State) (x : Seat) (j : Nat) (r : Request) :=
  match demand t x ((j+1)%3) with
  | some b => (narrower a db t x r b).mergeSort (before x)
  | none =>
    match demand t x ((j+2)%3) with
    | some b => (narrower a db t x r b).mergeSort (before x)
    | none => clip a t x (sortedAt a.d tab x r.1 r.2)

theorem candidates_eq (d : Catalogue) (t : State) (x : Seat) (j : Nat) (r : Request) :
    candidates (prepare d) (sortedTable d) (PairCheck.orders (prepare d)) t x j r =
      (PairCheck.survivors (prepare d) t x r).mergeSort (before x) := by
  have h (n : Nat) : n%3 ∈ [0,1,2] := by simp; omega
  simp only [candidates,narrower_eq,clip_eq]
  split
  · rename_i b hb; rw [PairCheck.narrowed_eq d t x r b _ (h _) hb]
  · split
    · rename_i b hb; rw [PairCheck.narrowed_eq d t x r b _ (h _) hb]
    · change (sortedAt d _ _ _ _).filter _ = _
      rw [sortedAt_eq,ordered_filter]; rfl

def picks (a : Tables) (tab : ContactsTable) (db : Orders) (t : State) (x : Seat) (j : Nat) :=
  (demand t x j).map (candidates a tab db t x j)

theorem picks_eq (d : Catalogue) (t : State) (x : Seat) (j : Nat) :
    picks (prepare d) (sortedTable d) (PairCheck.orders (prepare d)) t x j =
    (Indexed.contact (prepare d) t x j).map (fun ps => ps.mergeSort (before x)) := by
  rw [picks,←PairCheck.readAt_eq]
  simp only [PairCheck.readAt,Option.map_map,Function.comp_def,funext (candidates_eq d t x j),PairCheck.screen_eq]

/- A successful Indexed.contact list already checked inventory. A single fresh
   placement has neither a second occurrence nor any within-row conflicts. -/
@[inline] def next (a : Tables) (db : CornerStar.Cache) (q : Query) (t : State) (x : Seat) (p : Pose) :=
  if Compact.permits q (x,p) then
    let u := Indexed.insert (x,p) t
    if Geometric.localTest a db u u (x,p) then some u else none
  else none

theorem next_eq (a : Tables) (q : Query) (t : State) (x : Seat) (p : Pose)
    (fresh : look t x = none) (ok : clean a t x p) :
    next a (CornerStar.cache a.d) q t x p = grow a q t [(x,p)] := by
  have c := ((Bool.and_eq_true _ _).mp ok).1
  simp only [next,Geometric.single_eq,CornerStar.testStars_eq,grow,List.all_cons,List.all_nil,c,Bool.and_true,
    ← together_eq,together,List.filter_cons,List.filter_nil,fresh,Option.isNone_none,ite_true,prepend,
    List.foldr_cons,List.foldr_nil]
  cases Compact.permits q (x,p) <;> rfl

def walk (a : Tables) (db : CornerStar.Cache) (q : Query) (t : State) (x : Seat)
    (f : Callback) : List Pose → Nat → Nat
  | [], k => k
  | p::ps,k =>
    match next a db q t x p with
    | none => walk a db q t x f ps k
    | some u =>
      let j := f u k
      if j == 0 then 0 else walk a db q t x f ps j

theorem walk_eq (a : Tables) (q : Query) (t : State) (x : Seat)
    (fresh : look t x = none) (f : Callback) (ps : List Pose)
    (hc : ∀ p ∈ ps, clean a t x p) (k : Nat) :
    walk a (CornerStar.cache a.d) q t x f ps k =
    siblings a q t f (ps.map (fun p => [(x,p)])) k := by
  induction ps generalizing k with
  | nil => rfl
  | cons p ps ih =>
    specialize ih (fun u hu => hc u (List.mem_cons_of_mem _ hu))
    simp only [walk,List.map_cons,siblings,next_eq a q t x p fresh (hc p List.mem_cons_self),ih]; rfl

theorem contact_ok (a : Tables) (t : State) (x : Seat) (j : Nat) {ps : List Pose}
    (h : Indexed.contact a t x j = some ps) : ∀ p ∈ ps, clean a t x p := by
  simp only [Indexed.contact] at h
  cases q : look t (neighbour x j) <;>
    cases i : toward (neighbour x j) x <;> cases s : toward x (neighbour x j) <;>
    simp [q,i,s] at h
  subst ps
  exact fun _ hp => (List.mem_filter.mp hp).2

def handle (a : Tables) (tab : ContactsTable) (db : Orders) (st : CornerStar.Cache)
    (q : Query) (t : State) (x : Seat) (f : Callback) (k : Nat) :=
  if (look t x).isNone then
    match picks a tab db t x 0 with
    | some ps => walk a st q t x f ps k
    | none =>
      match picks a tab db t x 1 with
      | some ps => walk a st q t x f ps k
      | none =>
        match picks a tab db t x 2 with
        | some ps => walk a st q t x f ps k
        | none => 0
  else 0

theorem handle_eq (d : Catalogue) (q : Query) (t : State) (x : Seat) (f : Callback) (k : Nat) :
    handle (prepare d) (sortedTable d) (PairCheck.orders (prepare d)) (CornerStar.cache d) q t x f k =
    branch (prepare d) q t (Indexed.split (prepare d) t x) f k := by
  cases hx : look t x with
  | some p => simp [handle,Indexed.split,hx,branch]
  | none =>
    have eq (j : Nat) {ps : List Pose} (e : Indexed.contact (prepare d) t x j = some ps) :=
      walk_eq (prepare d) q t x hx f (ps.mergeSort (before x))
        (fun p hp => contact_ok _ _ _ _ e p (List.mem_mergeSort.mp hp)) k
    cases c0 : Indexed.contact (prepare d) t x 0 with
    | some ps =>
      simp only [handle,hx,picks_eq,c0,Option.map_some,Option.isNone_none,ite_true]
      erw [eq _ c0]
      simp [Indexed.split,hx,c0,branch]; rfl
    | none =>
      cases c1 : Indexed.contact (prepare d) t x 1 with
      | some ps =>
        simp only [handle,hx,picks_eq,c0,c1,Option.map_some,Option.map_none,Option.isNone_none,ite_true]
        erw [eq _ c1]
        simp [Indexed.split,hx,c0,c1,branch]; rfl
      | none =>
        cases c2 : Indexed.contact (prepare d) t x 2 with
        | some ps =>
          simp only [handle,hx,picks_eq,c0,c1,c2,Option.map_some,Option.map_none,Option.isNone_none,ite_true]
          erw [eq _ c2]
          simp [Indexed.split,hx,c0,c1,c2,branch]; rfl
        | none => simp [handle,hx,picks_eq,Indexed.split,c0,c1,c2,branch]

/- For a proposed tile with one fixed contact, the possible frames
   depend on the contact, hand and pose. Neither the other installed
   tiles nor the order of the proof occur in that table. -/
def isolated (i e j : Nat) : Test :=
  if i = j then .matchEdge i e else .openSide

structure Alone (t : State) (x : Seat) (i e : Nat) : Prop where
  size : t.bytes.size = 480
  fresh : look t x = none
  side : i < 3
  d0 : x ≠ neighbour x 0
  d1 : x ≠ neighbour x 1
  d2 : x ≠ neighbour x 2
  s0 : probe t x 0 = isolated i e 0
  s1 : probe t x 1 = isolated i e 1
  s2 : probe t x 2 = isolated i e 2

def entryAt (a : Tables) (v : CornerStar.Column) : Test → Option Nat
  | .openSide => some v.width
  | .blocked => none
  | .matchEdge _ e =>
    let r := rank a v.side e
    if r == v.width then none else some r

theorem isolated_eq (a : Tables) (t : State) (x : Seat) (p : Pose)
    (v : CornerStar.Column) (i e : Nat) (j : Fin 3) (ok : t.bytes.size = 480)
    (ne : x ≠ neighbour x j.val) (seen : probe t x j.val = isolated i e j.val) :
    Geometric.atPort a (Indexed.insert (x,p) t) Geometric.grid[x.val][j.val] v =
      entryAt a v (isolated i e j.val) := by
  have h : look (Indexed.insert (x,p) t) (neighbour x j.val) =
      look t (neighbour x j.val) := by
    simp only [look,Indexed.insert,look_put t.bytes t.row x _ p ok,ne,ite_false]
  rw [Geometric.atPort_eq a _ x j v]
  simp only [CornerStar.coordinate,h]
  simp only [probe] at seen
  cases he : look t (neighbour x j.val) with
  | none =>
    rw [he] at seen
    simp only at seen
    rw [← seen]; rfl
  | some z =>
    rw [he] at seen
    cases ha : toward x (neighbour x j.val) <;>
      cases hb : toward (neighbour x j.val) x <;>
      simp only [ha,hb] at seen
    all_goals try simp [isolated] at seen; split at seen <;> contradiction
    rw [← seen]; rfl

@[inline] def byHand (a : Tables) (st : CornerStar.Cache) (h p : Nat) :=
  if hh : h < 2 then
    if hp : p < 960 then st[h][p] else CornerStar.form a.d h p
  else CornerStar.form a.d h p

def portion (a : Tables) (st : CornerStar.Cache) (h i e : Nat) (p : Pose) :=
  let u := byHand a st h p
  match entryAt a u.a (isolated i e 0) with
  | none => 0
  | some r =>
    match entryAt a u.b (isolated i e 1) with
    | none => 0
    | some s =>
      match entryAt a u.c (isolated i e 2) with
      | none => 0
      | some l =>
        let w := r*u.a.stride+s*u.b.stride+l*u.c.stride
        (a.d.stars.getD (p/6) default).getD w default

set_option maxRecDepth 4000 in
theorem portion_eq (a : Tables) (st : CornerStar.Cache) (t : State)
    (x : Seat) (p : Pose) (i e : Nat) (h : Alone t x i e) :
    (portion a st (handBySeat x) i e p).testBit (CornerStar.bit x p) =
    Geometric.star a st (Indexed.insert (x,p) t) x p := by
  have q : byHand a st (handBySeat x) p = CornerStar.readPlan a.d st x p := rfl
  simp only [Geometric.star,portion,q,Array.getElem!_eq_getD]
  erw [isolated_eq a t x p _ i e 0 h.size h.d0 h.s0,
    isolated_eq a t x p _ i e 1 h.size h.d1 h.s1,
    isolated_eq a t x p _ i e 2 h.size h.d2 h.s2]
  cases ha : entryAt a (CornerStar.readPlan a.d st x p).a (isolated i e 0) <;>
    cases hb : entryAt a (CornerStar.readPlan a.d st x p).b (isolated i e 1) <;>
    cases hc : entryAt a (CornerStar.readPlan a.d st x p).c (isolated i e 2) <;> simp [ha,hb,hc]

@[inline] def vacantOwner (t : State) (x : Seat) (p : Pose) :=
  if h : tile p < 160 then !(spent t (tile p) h)
  else t.row.all (compatible (x,p))

theorem solitary_clean (a : Tables) (t : State) (x : Seat) (p : Pose)
    (i e : Nat) (h : Alone t x i e) :
    clean a t x p =
      (vacantOwner t x p && pair a (rawEdge (handBySeat x) i p) e) := by
  have same : clean a t x p =
      (can t (x,p) && (passes a x p (probe t x 0) &&
        (passes a x p (probe t x 1) && passes a x p (probe t x 2)))) := by
    simp only [passes_eq,clean,List.all_cons,List.all_nil,Bool.and_true]
    rfl
  rw [same,h.s0,h.s1,h.s2]
  have hi : i = 0 ∨ i = 1 ∨ i = 2 := by have := h.side; omega
  rcases hi with h0|h1|h2 <;> subst i <;>
    simp [can,h.fresh,vacantOwner,isolated,passes,edge,edgeTable,small_eq]

structure Offer where
  pose : Pose
  possible : Nat

def offer (a : Tables) (st : CornerStar.Cache) (h i e : Nat) (p : Pose) : Offer :=
  ⟨p, if pair a (rawEdge h i p) e then portion a st h i e p else 0⟩

@[inline] def neighbours (a : Tables) (st : CornerStar.Cache) (u : State) (x : Seat) :=
  Geometric.aroundPort a st u u x 0 &&
    (Geometric.aroundPort a st u u x 1 && Geometric.aroundPort a st u u x 2)

@[inline] def fromOffer (a : Tables) (st : CornerStar.Cache) (q : Query)
    (t : State) (x : Seat) (v : Offer) :=
  let p := v.pose
  if v.possible.testBit (CornerStar.bit x p) && vacantOwner t x p && Compact.permits q (x,p) then
    let u := Indexed.insert (x,p) t
    if neighbours a st u x then some u else none
  else none

set_option maxRecDepth 4000 in
theorem fromOffer_eq (a : Tables) (st : CornerStar.Cache) (q : Query)
    (t : State) (x : Seat) (i e : Nat) (h : Alone t x i e) (p : Pose) :
    fromOffer a st q t x (offer a st (handBySeat x) i e p) =
      if clean a t x p then next a st q t x p else none := by
  rw [solitary_clean a t x p i e h]
  simp only [fromOffer,offer,next,Geometric.localTest,neighbours]
  by_cases hp : pair a (rawEdge (handBySeat x) i p) e = true
  · simp only [hp,ite_true,portion_eq a st t x p i e h,Bool.and_true]
    simp only [Bool.and_eq_true]
    by_cases ha : vacantOwner t x p = true <;> by_cases hb : Compact.permits q (x,p) = true <;>
      by_cases hc : Geometric.star a st (Indexed.insert (x,p) t) x p = true <;> simp [ha,hb,hc]
  · simp [hp]

#print axioms portion_eq
#print axioms fromOffer_eq

theorem one_neighbour (a : Tables) (st : CornerStar.Cache) (t : State)
    (x : Seat) (p : Pose) (i e : Nat) (h : Alone t x i e) :
    neighbours a st (Indexed.insert (x,p) t) x =
        Geometric.aroundPort a st (Indexed.insert (x,p) t) (Indexed.insert (x,p) t) x i := by
  have empty (j : Nat) (ne : x ≠ neighbour x j)
      (eq : probe t x j = isolated i e j) (diff : i ≠ j) :
      Geometric.aroundPort a st (Indexed.insert (x,p) t) (Indexed.insert (x,p) t) x j = true := by
    have vacant : look t (neighbour x j) = none := by
      cases he : look t (neighbour x j) with
      | none => rfl
      | some z =>
        simp only [probe,he,isolated,diff,ite_false] at eq
        split at eq <;> contradiction
    have hh : look (Indexed.insert (x,p) t) (neighbour x j) = none := by
      rw [← vacant]
      simp only [look,Indexed.insert,look_put t.bytes t.row x _ p h.size,ne,ite_false]
    simp only [Geometric.aroundPort,hh]
  have hi : i = 0 ∨ i = 1 ∨ i = 2 := by have := h.side; omega
  rcases hi with h0|h1|h2 <;> subst i
  · simp only [neighbours,empty 1 h.d1 h.s1 (by decide),empty 2 h.d2 h.s2 (by decide),Bool.and_true]
  · simp only [neighbours,empty 0 h.d0 h.s0 (by decide),empty 2 h.d2 h.s2 (by decide),Bool.true_and,Bool.and_true]
  · simp only [neighbours,empty 0 h.d0 h.s0 (by decide),empty 1 h.d1 h.s1 (by decide),Bool.true_and]

#print axioms one_neighbour

@[inline] def fromLone (a : Tables) (st : CornerStar.Cache) (q : Query)
    (t : State) (x : Seat) (s : Geometric.TestStar) (v : Offer) :=
  let p := v.pose
  if v.possible.testBit (CornerStar.bit x p) && vacantOwner t x p && Compact.permits q (x,p) then
    if Geometric.testAt a st t x p s then some (Indexed.insert (x,p) t) else none
  else none

theorem fromLone_eq (a : Tables) (st : CornerStar.Cache) (q : Query)
    (t : State) (x : Seat) (i e : Nat) (h : Alone t x i e) (p : Pose) :
    fromLone a st q t x (Geometric.condition a st t x i) (offer a st (handBySeat x) i e p) =
      if clean a t x p then next a st q t x p else none := by
  rw [← fromOffer_eq a st q t x i e h p]
  simp only [fromOffer,fromLone,offer,one_neighbour a st t x p i e h,Geometric.condition_eq,Geometric.editNeighbour_eq a st t h.size]
#print axioms fromLone_eq

def usingOffers (a : Tables) (st : CornerStar.Cache) (q : Query) (t : State)
    (x : Seat) (f : Callback) (s : Geometric.TestStar) : List Offer → Nat → Nat
  | [], k => k
  | z::zs,k =>
    match fromLone a st q t x s z with
    | none => usingOffers a st q t x f s zs k
    | some u =>
      let j := f u k
      if j == 0 then 0 else usingOffers a st q t x f s zs j

theorem usingOffers_eq (a : Tables) (st : CornerStar.Cache) (q : Query) (t : State)
    (x : Seat) (f : Callback) (i e : Nat) (h : Alone t x i e)
    (ps : List Pose) (k : Nat) :
    usingOffers a st q t x f (Geometric.condition a st t x i) (ps.map (offer a st (handBySeat x) i e)) k =
      walk a st q t x f (clip a t x ps) k := by
  rw [clip_eq]
  induction ps generalizing k with
  | nil => rfl
  | cons p ps ih =>
    simp only [List.map_cons,usingOffers,List.filter_cons,fromLone_eq a st q t x i e h]
    cases clean a t x p <;> simp [ih,walk]

abbrev OfferTable := Vector (Vector (Vector (List Offer) 480) 3) 2

def material (a : Tables) (tab : ContactsTable) (st : CornerStar.Cache) : OfferTable :=
  Vector.ofFn fun h => Vector.ofFn fun i => Vector.ofFn fun e =>
    (tab[h][i][e]).map (offer a st h.val i.val e.val)

@[inline] def materialAt (a : Tables) (tab : ContactsTable) (st : CornerStar.Cache)
    (m : OfferTable) (x : Seat) (i e : Nat) :=
  let h := handBySeat x
  if hh : h < 2 then
    if hi : i < 3 then
      if he : e < 480 then m[h][i][e]
      else (sortedAt a.d tab x i e).map (offer a st h i e)
    else (sortedAt a.d tab x i e).map (offer a st h i e)
  else (sortedAt a.d tab x i e).map (offer a st h i e)

theorem materialAt_eq (a : Tables) (tab : ContactsTable) (st : CornerStar.Cache)
    (x : Seat) (i e : Nat) :
    materialAt a tab st (material a tab st) x i e =
      (sortedAt a.d tab x i e).map (offer a st (handBySeat x) i e) := by
  by_cases h : handBySeat x < 2 <;> by_cases k : i < 3 <;> by_cases v : e < 480 <;>
    simp [sortedAt,materialAt,material,h,k,v]

@[inline] def readyFor (t : State) (x : Seat) (i e : Nat) : Bool :=
  decide (t.bytes.size = 480 ∧ look t x = none ∧ i < 3 ∧ x ≠ neighbour x 0 ∧
    x ≠ neighbour x 1 ∧ x ≠ neighbour x 2 ∧ probe t x 0 = isolated i e 0 ∧
    probe t x 1 = isolated i e 1 ∧ probe t x 2 = isolated i e 2)

theorem readyFor_ok (t : State) (x : Seat) (i e : Nat) (h : readyFor t x i e) :
    Alone t x i e := by
  simp only [readyFor,decide_eq_true_eq] at h
  rcases h with ⟨a,b,c,d,f,g,s,t,u⟩
  exact ⟨a,b,c,d,f,g,s,t,u⟩

@[inline] def chooseRun (a : Tables) (tab : ContactsTable) (db : Orders) (st : CornerStar.Cache)
    (m : OfferTable) (q : Query) (t : State) (x : Seat) (j : Nat) (r : Request)
    (f : Callback) (k : Nat) :=
  match demand t x ((j+1)%3) with
  | some b => walk a st q t x f ((narrower a db t x r b).mergeSort (before x)) k
  | none =>
    match demand t x ((j+2)%3) with
    | some b => walk a st q t x f ((narrower a db t x r b).mergeSort (before x)) k
    | none =>
      if readyFor t x r.1 r.2 then
        usingOffers a st q t x f (Geometric.condition a st t x r.1) (materialAt a tab st m x r.1 r.2) k
      else walk a st q t x f (clip a t x (sortedAt a.d tab x r.1 r.2)) k

theorem chooseRun_eq (a : Tables) (tab : ContactsTable) (db : Orders)
    (st : CornerStar.Cache) (q : Query) (t : State) (x : Seat) (j : Nat) (r : Request)
    (f : Callback) (k : Nat) :
    chooseRun a tab db st (material a tab st) q t x j r f k =
      walk a st q t x f (candidates a tab db t x j r) k := by
  simp only [chooseRun,candidates]
  split
  · rfl
  · split
    · rfl
    · split
      · rename_i h
        rw [materialAt_eq,usingOffers_eq a st q t x f r.1 r.2 (readyFor_ok t x _ _ h)]
      · rfl

def isolatedHandle (a : Tables) (tab : ContactsTable) (db : Orders) (st : CornerStar.Cache)
    (m : OfferTable) (q : Query) (t : State) (x : Seat) (f : Callback) (k : Nat) :=
  if (look t x).isNone then
    match demand t x 0 with
    | some r => chooseRun a tab db st m q t x 0 r f k
    | none =>
      match demand t x 1 with
      | some r => chooseRun a tab db st m q t x 1 r f k
      | none =>
        match demand t x 2 with
        | some r => chooseRun a tab db st m q t x 2 r f k
        | none => 0
  else 0

theorem isolatedHandle_eq (a : Tables) (tab : ContactsTable) (db : Orders) (st : CornerStar.Cache)
    (q : Query) (t : State) (x : Seat) (f : Callback) (k : Nat) :
    isolatedHandle a tab db st (material a tab st) q t x f k = handle a tab db st q t x f k := by
  simp only [isolatedHandle,handle,picks]
  cases demand t x 0 <;> cases demand t x 1 <;> cases demand t x 2 <;>
    simp only [Option.map_some,Option.map_none,chooseRun_eq]

#print axioms isolatedHandle_eq

structure Reader (d : Catalogue) where
  old : CornerChecked.Reader d
  seat : Query → State → Seat → Callback → Nat → Nat
  correct : ∀ q t x f k, seat q t x f k = branch old.base q t (Indexed.split old.base t x) f k

def make (d : Catalogue) : Reader d :=
  let a := FanRead.make d
  let tab := sortedTable d
  let st := CornerStar.cache d
  ⟨a,isolatedHandle a.base tab (PairCheck.orders a.base) st (material a.base tab st), by
    intro q t x f k
    rw [isolatedHandle_eq,a.correct]
    exact handle_eq d q t x f k⟩

variable {d : Catalogue}

def visit (a : Reader d) (q : Query) (data : ByteArray) : Nat → State → Nat → Nat
  | 0,_,_ => 0
  | n+1,t,k =>
    let op := LocalTree.read data k
    if h : op < 160 then
      a.seat q t ⟨op,h⟩ (visit a q data n) (k+1)
    else
      let id := LocalTree.read data (k+1)
      if hy : id < 160 then
        let y : Seat := ⟨id,hy⟩
        if op < 193 then
          if closedAt a.old.base.d (look t) 5280 y (op-160) && allSeats.any (fun x => (look t x).isNone)
          then k+2 else 0
        else if op < 196 then
          a.old.handle q t y (op-193) (visit a q data n) (k+2)
        else 0
      else 0

theorem visit_eq (a : Reader d) (q : Query) (data : ByteArray) (fuel : Nat) :
    visit a q data fuel = CornerChecked.visit a.old q data fuel := by
  induction fuel with
  | zero => funext t k; rfl
  | succ n ih =>
    funext t k
    simp only [visit,CornerChecked.visit,ih,a.correct]

def accept (a : Reader d) (r : Row) (q : Query) (data : ByteArray) : Bool :=
  if together r then data.size != 0 && visit a q data 161 (build r) 0 == data.size
  else Indexed.accept a.old.base r q data

theorem accept_old (a : Reader d) : accept a = CornerChecked.accept a.old := by
  funext r q data
  simp only [accept,CornerChecked.accept,visit_eq]

def run (a : Reader d) : List Event → Group → Group → Bool
  | [],todo,exits => todo.isEmpty && exits.isEmpty
  | _::_,[],_ => false
  | .emit::_,_::_,[] => false
  | .emit::es,r::rs,out::outs => decide (r = out) && run a es rs outs
  | .split q data::es,r::rs,exits =>
    LocalTree.vacant r q.seat && decide q.kept.Nodup && accept a r q data &&
      run a es (children r q ++ rs) exits

theorem run_old (a : Reader d) : run a = CornerChecked.run a.old := by
  funext events todo exits
  induction events generalizing todo exits with
  | nil => rfl
  | cons e es ih =>
    cases todo <;> cases exits <;> cases e <;>
      simp only [run,CornerChecked.run,accept_old,ih]

theorem accept_eq (a : Reader d) : accept a = Indexed.accept (prepare d) :=
  (accept_old a).trans (CornerChecked.accept_indexed a.old)
theorem run_eq (a : Reader d) : run a = Indexed.run (prepare d) :=
  (run_old a).trans (CornerChecked.run_indexed a.old)

variable {b : Board} {r : Row} {q : Query}
  {gs : List Transport.Map} {ss : List Recovery.Layer} {data : ByteArray}

theorem checked_coverage (a : Reader d) (answer : Line.Answer d b)
    (pass : Ground.audit d gs ss = true) (hr : Holds b r)
    (accepted : accept a r q data = true) : b q.seat ∈ q.kept := by
  rw [accept_old] at accepted
  exact CornerChecked.checked_coverage a.old answer pass hr accepted

theorem checked_job (a : Reader d) (answer : Line.Answer d b)
    (pass : Ground.audit d gs ss = true) (hr : Holds b r)
    {events : List Event} {exits : Group}
    (yes : run a events [r] exits = true) : Covers b exits := by
  rw [run_old] at yes
  exact CornerChecked.checked_job a.old answer pass hr yes

theorem checked_closed (a : Reader d) (answer : Line.Answer d b)
    (pass : Ground.audit d gs ss = true) {events : List Event}
    (yes : run a events [r] [] = true) : ¬ Holds b r := by
  rw [run_old] at yes
  exact CornerChecked.checked_closed a.old answer pass yes

#print axioms handle_eq
#print axioms accept_eq
#print axioms run_eq
#print axioms checked_coverage
#print axioms checked_job
#print axioms checked_closed
end Gold.StreamCheck
