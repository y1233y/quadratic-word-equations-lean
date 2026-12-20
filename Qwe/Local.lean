import Std

/-!
# Finite tests of §11–12 and Appendix A.4

A row of signed integers is the normalized bottom row, with top row
[1,...,n]. An occurrence of -i represents the barred copy of i. In a
move word, false represents 0 (top wins), true represents 1 (bottom wins).

The theorem 'allPass' below replays explicit bounded paths. The search
routine used to find the certificates is external and is not a hypothesis
of that theorem. These tests concern normalized projections only. The
lifting of paths and the argument reducing general instances to the
finite cases are separate mathematical statements.
-/
namespace Qwe.Local

abbrev Row := List Int

def indices (n : Nat) : List Nat := (List.range n).map Nat.succ

def top (n : Nat) : Row := (indices n).map Int.ofNat

def firstName (p : Row) : Nat := (p.headD 0).natAbs

/-- All names 1,...,n must occur, hence each occurs exactly once.
    The two heads are distinct. Reducibility is deliberately allowed. -/
def valid (p : Row) : Bool :=
  let names := p.map Int.natAbs
  (1 < firstName p) && (indices p.length).all (fun i => names.contains i)

/-- Name positions start at one. Zero signals a missing name. -/
def renameIn (x : Int) (u : Row) (i : Nat) : Int :=
  match u with
  | [] => 0
  | y :: ys =>
    if x == y then Int.ofNat i else
    if x == -y then -(Int.ofNat i) else renameIn x ys (i+1)

def normalize (u v : Row) : Row := v.map (fun x => renameIn x u 1)

/-- Literal substitution of the loser followed by the winner.
    The image of a barred occurrence is the inverse word. -/
def replace (winner loser z : Int) : Row :=
  if z == winner then [loser, winner]
  else if z == -winner then [-winner, -loser]
  else [z]

def move (p : Row) (bottom : Bool) : Option Row := do
  let y :: _ := p | none
  if !valid p then none else
    let (winner, loser) := if bottom then (y, 1) else (1, y)
    let sub := replace winner loser
    let a :: u := (top p.length).flatMap sub | none
    let b :: v := p.flatMap sub | none
    let result := normalize u v
    if a == loser && b == loser && u.length == p.length &&
        v.length == p.length && valid result then some result else none

/-- A path of exactly d successive positive or negative ordinary moves. -/
inductive Path : Row → Nat → Row → Prop where
  | stop (p : Row) : Path p 0 p
  | step {p q r : Row} {b : Bool} {d : Nat} :
      move p b = some q → Path q d r → Path p (d+1) r

def replay (p : Row) : List Bool → Option Row
  | [] => some p
  | b :: bs => (move p b).bind (fun q => replay q bs)

theorem replay_path {p q : Row} {bs : List Bool} (h : replay p bs = some q) :
    Path p bs.length q := by
  induction bs generalizing p with
  | nil =>
    simp [replay] at h
    subst q
    exact .stop p
  | cons b bs ih =>
    cases e : move p b with
    | none => simp [replay, e] at h
    | some r =>
      have h' : replay r bs = some q := by simpa [replay, e] using h
      exact .step e (ih h')

/-- Keep exactly the names specified by k, checking they are sorted,
    distinct, in range, and include the top and bottom heads. -/
def project (p : Row) (k : List Nat) : Option Row :=
  if k == (indices p.length).filter (fun i => k.contains i) &&
      k.contains 1 && k.contains (firstName p) then
    some (normalize (k.map Int.ofNat) (p.filter (fun x => k.contains x.natAbs)))
  else none

def pattern : Row := [4, -2, -3, 1]

/-- Test the prefix inequalities of Appendix A.1. -/
def irreducible (p : Row) : Bool :=
  (indices (p.length-1)).all fun i =>
    (p.take i).any fun x => i < x.natAbs

/-- Contract each top gap to a vertex numbered by its preceding variable.
    The two starting points of the heads coincide. The root is vertex n.
    The remaining edges are the consecutive bottom gaps. -/
def contractedEdges (p : Row) : List (Nat × Nat) :=
  let h := if (p.headD 0) > 0 then firstName p - 1 else firstName p
  let endpoints := p.map fun x =>
    let i := x.natAbs
    let start := if i == 1 then h else i - 1
    if x > 0 then (start, i) else (i, start)
  (endpoints.map Prod.snd).zip (endpoints.tail.map Prod.fst ++ [p.length])

/-- Starting at the root, propagate reachability across undirected
    edges. In a five-vertex graph four extensions suffice. -/
def typeFive (p : Row) : Bool :=
  let edges := contractedEdges p
  let extend := fun seen : List Nat =>
    (indices 5).filter fun i =>
      seen.contains i || edges.any fun e =>
        (e.1 == i && seen.contains e.2) || (e.2 == i && seen.contains e.1)
  let start := [p.length]
  p.length == 5 && (extend (extend (extend (extend start)))).length == 5

/-- A projection onto the one-cycle five-name shape, with a further
    projection to P retaining both heads. We check this directly. -/
def five (p : Row) (k : List Nat) : Bool :=
  valid p && irreducible p && typeFive p && project p k == some pattern

def ShortPath (p q : Row) : Prop := ∃ d, d ≤ 12 ∧ Path p d q

/-- The two alternatives in Definition 31 of the paper, on normalized
    signed rows. The move test does not require irreducibility. -/
def Passes (p : Row) : Prop :=
  valid p = true ∧ p.length ≤ 7 ∧
  ∃ w : Row, valid w = true ∧ w.length = p.length ∧ ShortPath w p ∧
    ((ShortPath p w ∧ ∃ k, project w k = some pattern) ∨
      ∃ k r h, project w k = some r ∧ five r h = true)

inductive Evidence where
  | roundTrip (forward : List Bool)
  | oneWay (keepFour : List Nat)

structure Cert where
  row : Row
  via : Row
  keep : List Nat
  backward : List Bool
  evidence : Evidence

def checkExtra (p w : Row) (k : List Nat) : Evidence → Bool
  | .roundTrip f => f.length ≤ 12 && replay p f == some w && project w k == some pattern
  | .oneWay h =>
    match project w k with
    | some r => five r h
    | none => false

def check (c : Cert) : Bool :=
  valid c.row && c.row.length ≤ 7 && valid c.via && c.via.length == c.row.length &&
    c.backward.length ≤ 12 && replay c.via c.backward == some c.row &&
    checkExtra c.row c.via c.keep c.evidence

theorem check_passes {c : Cert} (hc : check c = true) : Passes c.row := by
  rcases c with ⟨p, w, k, b, f⟩
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hc
  rcases hc with ⟨⟨⟨⟨⟨⟨hp, hs⟩, hw⟩, hsz⟩, hb⟩, hr⟩, hf⟩
  refine ⟨hp, hs, w, hw, hsz, ⟨b.length, hb, replay_path hr⟩, ?_⟩
  cases f with
  | roundTrip a =>
    simp only [checkExtra, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hf
    exact Or.inl ⟨⟨a.length, hf.1.1, replay_path hf.1.2⟩, k, hf.2⟩
  | oneWay h =>
    right
    cases e : project w k with
    | none => simp [checkExtra, e] at hf
    | some r => exact ⟨k, r, h, e, by simpa [checkExtra, e] using hf⟩

/-! ## Exhaustive generation of the rows in Appendix A.4 -/

/-- The thirteen explicit cases listed in Appendix A.4. -/
def base : List Row :=
  [
  -- DbcA
  [4, -2, -3, 1],
  -- DcAb
  [4, -3, 1, -2],
  -- CdbA
  [3, -4, -2, 1],
  -- CdaB
  [3, -4, -1, 2],
  -- bDac
  [-2, 4, -1, -3],
  -- caBEd
  [-3, -1, 2, 5, -4],
  -- caEBd
  [-3, -1, 5, 2, -4],
  -- bCaEd
  [-2, 3, -1, 5, -4],
  -- eCaBd
  [-5, 3, -1, 2, -4],
  -- eDaBc
  [-5, 4, -1, 2, -3],
  -- dEaBc
  [-4, 5, -1, 2, -3],
  -- ECdbA
  [5, 3, -4, -2, 1],
  -- EdbCA
  [5, -4, -2, 3, 1]]

structure Cell where
  up : Nat
  lo : Nat
  plus : Bool
  deriving BEq

/-- The cells 0 to 10 from the triple table, in order. -/
def cells : List Cell :=
  [ ⟨1,1,true⟩, ⟨1,4,false⟩, ⟨2,2,true⟩, ⟨2,3,false⟩, ⟨3,2,false⟩,
    ⟨3,3,true⟩, ⟨4,1,false⟩, ⟨4,4,true⟩, ⟨4,5,false⟩, ⟨5,4,false⟩, ⟨5,5,true⟩ ]

def upperOrder : List Nat := [0,1,3,2,5,4,6,8,7,9,10]
def lowerOrder : List Nat := [0,6,4,2,5,3,1,9,7,8,10]

def atSlots (p : Row) (items : List (Nat × Int)) : Row :=
  ((indices p.length).zip p).flatMap fun (i,x) =>
    x :: items.filterMap (fun (j,y) => if j == i then some y else none)

def signedName (c : Cell) (i : Int) : Int := if c.plus then i else -i

def insertOne (p : Row) (c : Cell) : Row :=
  let x := Int.ofNat (p.length + 1)
  normalize (atSlots (top p.length) [(c.up, x)]) (atSlots p [(c.lo, signedName c x)])

def separated : Row := [5,-4,3,-2,1]

def boundary : List Row :=
  (indices 3).flatMap fun i =>
    [insertOne [3,-2,1,-4] ⟨4,i,i == 3⟩,
     insertOne [3,-2,1,-4] ⟨i,4,i == 3⟩]

def singles : List Row :=
  (indices 5).flatMap fun i => (indices 5).flatMap fun j =>
    [false, true].filterMap fun plus =>
      let c : Cell := ⟨i,j,plus⟩
      if (!plus || ((i == 5) == (j == 5))) && !cells.contains c
      then some (insertOne separated c) else none

def byPriority {α : Type} (first : Bool) (x y : α) : List α :=
  if first then [x, y] else [y, x]

def insertTwo (a b : Cell) (up lo : Bool) : Row :=
  normalize (atSlots (top 5) (byPriority up (a.up, 6) (b.up, 7)))
    (atSlots separated (byPriority lo (a.lo, signedName a 6) (b.lo, signedName b 7)))

/-- Priorities break ties in the same slot and are otherwise ignored. -/
def before (i j : Nat) (priority : Bool) : Bool :=
  i < j || (i == j && priority)

def needsTest (i j : Nat) (a b : Cell) (up lo : Bool) : Bool :=
  let s := before a.up b.up up
  let t := before a.lo b.lo lo
  if i == j then
    i != 10 && ((s == t) != a.plus)
  else
    (s != decide (upperOrder.idxOf i < upperOrder.idxOf j)) ||
    (t != decide (lowerOrder.idxOf i < lowerOrder.idxOf j))

def doubles : List Row :=
  let numbered := (List.range cells.length).zip cells
  numbered.flatMap fun (i,a) => numbered.flatMap fun (j,b) =>
    [false,true].flatMap fun up => [false,true].filterMap fun lo =>
      if needsTest i j a b up lo then some (insertTwo a b up lo) else none

def required : List Row := base ++ boundary ++ singles ++ doubles

/-! ## Path certificates

Each entry supplies the start row, the auxiliary row, names to retain,
the path from the auxiliary row to the start, then either a forward
path or four names witnessing the five-name condition. -/
def witnesses : List Cert :=
[
  -- CdaB
  ⟨[3, -4, -1, 2], [4, -2, -3, 1], [1, 2, 3, 4], [true, true, false, true, false, true], .roundTrip [false, true, false]⟩,
  -- CdbA
  ⟨[3, -4, -2, 1], [4, -2, -3, 1], [1, 2, 3, 4], [true, true, false, true, false], .roundTrip [true, false, true, false]⟩,
  -- DbcA
  ⟨[4, -2, -3, 1], [4, -2, -3, 1], [1, 2, 3, 4], [], .roundTrip []⟩,
  -- DcAb
  ⟨[4, -3, 1, -2], [4, -2, -3, 1], [1, 2, 3, 4], [false, false, true, false, true], .roundTrip [false, true, false, true]⟩,
  -- bDac
  ⟨[-2, 4, -1, -3], [4, -2, -3, 1], [1, 2, 3, 4], [false, false, true], .roundTrip [false, true, false, true, false, true]⟩,
  -- CbAEd
  ⟨[3, -2, 1, 5, -4], [5, -4, -2, -3, 1], [1, 2, 3, 4, 5], [false, true, true, false, true], .oneWay [1, 2, 3, 5]⟩,
  -- CbAeD
  ⟨[3, -2, 1, -5, 4], [5, -3, -4, -2, 1], [1, 2, 3, 4, 5], [true, false, false, true, false], .oneWay [1, 3, 4, 5]⟩,
  -- CbeAd
  ⟨[3, -2, -5, 1, -4], [5, -2, -3, -4, 1], [1, 2, 3, 4, 5], [false, false, false, true, true, false, false, true], .oneWay [1, 2, 3, 5]⟩,
  -- CebAd
  ⟨[3, -5, -2, 1, -4], [5, -2, -4, 1, -3], [1, 2, 4, 5], [true, true, true, false, true, false], .roundTrip [true, false, true, false]⟩,
  -- DbAec
  ⟨[4, -2, 1, -5, -3], [5, -2, -3, -4, 1], [1, 2, 3, 4, 5], [true, true, true, false, false, true, true, false], .oneWay [1, 2, 3, 5]⟩,
  -- DcAeb
  ⟨[4, -3, 1, -5, -2], [4, -2, -5, -3, 1], [1, 2, 3, 4], [false, false, false, true, false, true], .roundTrip [false, true, false, true]⟩,
  -- ECdbA
  ⟨[5, 3, -4, -2, 1], [4, -2, 5, -3, 1], [1, 2, 3, 4], [true, true, false, true, false], .roundTrip [false, true, false, true, false]⟩,
  -- EdbCA
  ⟨[5, -4, -2, 3, 1], [5, -2, -4, 1, 3], [1, 2, 4, 5], [true, true], .roundTrip [true, true]⟩,
  -- bCaEd
  ⟨[-2, 3, -1, 5, -4], [5, -4, -2, -3, 1], [1, 2, 3, 4, 5], [false, true, true], .oneWay [1, 2, 3, 5]⟩,
  -- caBEd
  ⟨[-3, -1, 2, 5, -4], [5, -2, -4, 1, 3], [1, 2, 3, 4, 5], [true, true, false, true], .oneWay [1, 2, 4, 5]⟩,
  -- caEBd
  ⟨[-3, -1, 5, 2, -4], [4, -2, 5, -3, 1], [1, 2, 3, 4, 5], [true, true, false, true, false, false, false, true], .oneWay [1, 2, 3, 4]⟩,
  -- dEaBc
  ⟨[-4, 5, -1, 2, -3], [5, -2, -3, -4, 1], [1, 2, 3, 4, 5], [false, false, true, false], .oneWay [1, 2, 3, 5]⟩,
  -- eCaBd
  ⟨[-5, 3, -1, 2, -4], [5, -2, 3, -4, 1], [1, 2, 4, 5], [false, false, true, false, true, true, false, false, true, true, false, false], .roundTrip [true, false, false, true, false, true, false, true]⟩,
  -- eDaBc
  ⟨[-5, 4, -1, 2, -3], [4, -2, -3, -5, 1], [1, 2, 3, 4, 5], [false, false, true, false], .oneWay [1, 2, 3, 4]⟩,
  -- EdCbAf
  ⟨[5, -4, 3, -2, 1, -6], [6, -3, -4, 1, -5, -2], [1, 2, 3, 4, 6], [true, false, false, true, false], .oneWay [1, 3, 4, 5]⟩,
  -- EdCfbA
  ⟨[5, -4, 3, -6, -2, 1], [5, -2, 3, -4, -6, 1], [1, 2, 4, 5, 6], [true, true, false, true, true, false], .oneWay [1, 2, 3, 4]⟩,
  -- EdfCbA
  ⟨[5, -4, -6, 3, -2, 1], [6, -4, -2, -3, -5, 1], [1, 2, 3, 6], [true, true, false, false, true, true, true, false], .roundTrip [true, false, false, true, true, true, false, false]⟩,
  -- EfdCbA
  ⟨[5, -6, -4, 3, -2, 1], [5, -6, -2, 3, -4, 1], [1, 2, 4, 5, 6], [true, true, false, false, true, true, false], .oneWay [1, 2, 3, 4]⟩,
  -- FCeDbA
  ⟨[6, 3, -5, 4, -2, 1], [6, -2, 5, -4, 1, 3], [1, 2, 3, 4, 6], [false, false, true, false, true, false], .oneWay [1, 2, 4, 5]⟩,
  -- FDeCbA
  ⟨[6, 4, -5, 3, -2, 1], [5, -2, 6, -3, -4, 1], [1, 2, 3, 4, 5], [true, true, false, true, true, false], .oneWay [1, 2, 3, 5]⟩,
  -- FEdCbA
  ⟨[6, 5, -4, 3, -2, 1], [5, -2, 6, 3, -4, 1], [1, 2, 4, 5, 6], [true, true, false, true, true, false], .oneWay [1, 2, 3, 4]⟩,
  -- FbeDcA
  ⟨[6, -2, -5, 4, -3, 1], [6, -2, -5, 4, -3, 1], [1, 2, 3, 6], [], .roundTrip []⟩,
  -- FceDbA
  ⟨[6, -3, -5, 4, -2, 1], [6, -3, -5, 4, -2, 1], [1, 3, 5, 6], [], .roundTrip []⟩,
  -- FdCEbA
  ⟨[6, -4, 3, 5, -2, 1], [5, -2, 6, -4, 3, 1], [1, 2, 3, 4, 5], [false, false], .oneWay [1, 2, 4, 5]⟩,
  -- FdCbeA
  ⟨[6, -4, 3, -2, -5, 1], [6, -4, 3, -2, -5, 1], [1, 2, 5, 6], [], .roundTrip []⟩,
  -- FdCebA
  ⟨[6, -4, 3, -5, -2, 1], [6, -4, 3, -5, -2, 1], [1, 4, 5, 6], [], .roundTrip []⟩,
  -- FdECbA
  ⟨[6, -4, 5, 3, -2, 1], [5, 3, -2, 6, -4, 1], [1, 2, 4, 5], [false, false, false], .roundTrip [false, false]⟩,
  -- FdeCbA
  ⟨[6, -4, -5, 3, -2, 1], [6, -4, -5, 3, -2, 1], [1, 4, 5, 6], [], .roundTrip []⟩,
  -- FeBDcA
  ⟨[6, -5, 2, 4, -3, 1], [4, -5, -2, 6, -3, 1], [1, 2, 3, 4, 5], [true, true, false, false, false, true], .oneWay [1, 2, 3, 4]⟩,
  -- FeCbAd
  ⟨[6, -5, 3, -2, 1, -4], [6, -2, 3, -4, 1, -5], [1, 2, 4, 5, 6], [false, false, true, false, false, true], .oneWay [1, 2, 3, 5]⟩,
  -- FeCbDA
  ⟨[6, -5, 3, -2, 4, 1], [6, -2, 5, -4, 1, 3], [1, 2, 3, 4, 6], [true, true], .oneWay [1, 2, 4, 5]⟩,
  -- FeCbdA
  ⟨[6, -5, 3, -2, -4, 1], [6, -5, 3, -2, -4, 1], [1, 2, 4, 6], [], .roundTrip []⟩,
  -- FeCdbA
  ⟨[6, -5, 3, -4, -2, 1], [4, -2, 6, -5, -3, 1], [1, 2, 3, 4, 6], [true, true, false, true, false], .oneWay [1, 2, 3, 4]⟩,
  -- FeDBcA
  ⟨[6, -5, 4, 2, -3, 1], [4, -2, -5, 6, -3, 1], [1, 2, 3, 4, 6], [true, true, false, false, false, true], .oneWay [1, 2, 3, 4]⟩,
  -- FeDCbA
  ⟨[6, -5, 4, 3, -2, 1], [6, -2, 3, -4, -5, 1], [1, 2, 4, 5, 6], [true, true, false, true, true, true, false], .oneWay [1, 2, 3, 5]⟩,
  -- FeDbAc
  ⟨[6, -5, 4, -2, 1, -3], [6, -3, -4, -2, -5, 1], [1, 2, 5, 6], [false, false, true, true, false, false, false, true], .roundTrip [false, true, true, false, false, false, true, true]⟩,
  -- FeDbCA
  ⟨[6, -5, 4, -2, 3, 1], [6, -3, 2, -5, 1, 4], [1, 3, 5, 6], [true, true, true], .roundTrip [true, true]⟩,
  -- FeDbcA
  ⟨[6, -5, 4, -2, -3, 1], [6, -5, 4, -2, -3, 1], [1, 2, 3, 6], [], .roundTrip []⟩,
  -- FeDcAb
  ⟨[6, -5, 4, -3, 1, -2], [6, -5, -2, -3, -4, 1], [1, 2, 3, 4, 6], [false, false, false, true, false, true, false], .oneWay [1, 2, 3, 5]⟩,
  -- FeDcBA
  ⟨[6, -5, 4, -3, 2, 1], [6, -2, 4, -5, 1, 3], [1, 2, 3, 5, 6], [false, false, true, false, false, true], .oneWay [1, 2, 4, 5]⟩,
  -- FebDcA
  ⟨[6, -5, -2, 4, -3, 1], [6, -5, -2, 4, -3, 1], [1, 2, 3, 6], [], .roundTrip []⟩,
  -- FecDbA
  ⟨[6, -5, -3, 4, -2, 1], [4, -2, 6, -5, -3, 1], [1, 2, 3, 4, 6], [false, false], .oneWay [1, 2, 3, 4]⟩,
  -- EdCbfgA
  ⟨[5, -4, 3, -2, -6, -7, 1], [6, 2, -3, 4, -5, -7, 1], [1, 3, 5, 6, 7], [true, true, true, true, false, false, false, true], .oneWay [1, 2, 3, 4]⟩,
  -- EdCbgAF
  ⟨[5, -4, 3, -2, -7, 1, 6], [7, 4, -2, 6, -5, 3, 1], [1, 2, 3, 5, 7], [true, false, true, false, false, false], .oneWay [1, 2, 4, 5]⟩,
  -- FdCbAGe
  ⟨[6, -4, 3, -2, 1, 7, -5], [7, -3, 6, 2, -5, 4, 1], [1, 2, 3, 5, 7], [false, true, false, true, true, true], .oneWay [1, 3, 4, 5]⟩,
  -- FdCbEgA
  ⟨[6, -4, 3, -2, 5, -7, 1], [7, -3, -5, 1, -6, -2, 4], [1, 2, 3, 5, 7], [true, false, false, true, false, true], .oneWay [1, 3, 4, 5]⟩,
  -- FeDcgbA
  ⟨[6, -5, 4, -3, -7, -2, 1], [7, -3, -5, 1, -6, -2, 4], [1, 2, 3, 5, 7], [true, false, false, true, true, false], .oneWay [1, 3, 4, 5]⟩,
  -- GCBfEdA
  ⟨[7, 3, 2, -6, 5, -4, 1], [6, -4, -5, -7, 1, -2, 3], [1, 2, 4, 5, 6], [true, false, false, false, false, true, false, false], .oneWay [1, 3, 4, 5]⟩,
  -- GCfEdbA
  ⟨[7, 3, -6, 5, -4, -2, 1], [5, -2, -4, 7, 1, -6, 3], [1, 2, 4, 5], [true, true, false, false, false], .roundTrip [false, false, false, true, true]⟩,
  -- GdCbAef
  ⟨[7, -4, 3, -2, 1, -5, -6], [7, 2, -3, 4, -5, 1, -6], [1, 3, 5, 6, 7], [false, false, false, false, true, true, true, false], .oneWay [1, 2, 3, 5]⟩,
  -- GdCbEAf
  ⟨[7, -4, 3, -2, 5, 1, -6], [6, -3, -4, 1, 7, -5, -2], [1, 2, 3, 4, 6], [true, false, false, true, false, false], .oneWay [1, 3, 4, 5]⟩,
  -- GdCbFEA
  ⟨[7, -4, 3, -2, 6, 5, 1], [7, -3, 6, 2, -5, 1, 4], [1, 2, 3, 5, 7], [true, false, false, true, true, false], .oneWay [1, 3, 4, 5]⟩,
  -- GeDcFbA
  ⟨[7, -5, 4, -3, 6, -2, 1], [6, -2, 7, -5, 4, -3, 1], [1, 2, 3, 4, 6], [false, false], .oneWay [1, 2, 3, 5]⟩,
  -- GefdCbA
  ⟨[7, -5, -6, -4, 3, -2, 1], [7, -5, -6, -4, 3, -2, 1], [1, 5, 6, 7], [], .roundTrip []⟩,
  -- GfBeDcA
  ⟨[7, -6, 2, -5, 4, -3, 1], [5, -2, 7, -3, 1, -6, 4], [1, 2, 3, 5], [false, false, true, true, true], .roundTrip [true, true, true, false, false]⟩,
  -- GfCEDbA
  ⟨[7, -6, 3, 5, 4, -2, 1], [7, -2, 6, -5, 3, 1, 4], [1, 2, 3, 5, 7], [true, true, false, false, true, false, false], .oneWay [1, 2, 4, 5]⟩,
  -- GfCEdbA
  ⟨[7, -6, 3, 5, -4, -2, 1], [5, -2, -4, 7, -6, 1, 3], [1, 2, 4, 5], [true, true, false, false, false], .roundTrip [false, false, false, true, true]⟩,
  -- GfCeDbA
  ⟨[7, -6, 3, -5, 4, -2, 1], [6, -2, 7, -3, 1, -5, 4], [1, 2, 3, 6], [false, false, true, true, true], .roundTrip [true, true, true, false, false]⟩,
  -- GfDCEbA
  ⟨[7, -6, 4, 3, 5, -2, 1], [7, -2, -6, 3, 1, -4, 5], [1, 2, 3, 6, 7], [true, true, false, true, false, true, false], .oneWay [1, 2, 4, 5]⟩,
  -- GfDcEbA
  ⟨[7, -6, 4, -3, 5, -2, 1], [5, -2, 7, -6, 4, -3, 1], [1, 2, 3, 4, 5], [false, false], .oneWay [1, 2, 3, 5]⟩,
  -- GfEcdbA
  ⟨[7, -6, 5, -3, -4, -2, 1], [7, -6, 5, -3, -4, -2, 1], [1, 3, 4, 7], [], .roundTrip []⟩,
  -- GfEdbcA
  ⟨[7, -6, 5, -4, -2, -3, 1], [7, -6, 5, -4, -2, -3, 1], [1, 2, 3, 7], [], .roundTrip []⟩,
  -- GfdCEbA
  ⟨[7, -6, -4, 3, 5, -2, 1], [5, -2, 7, -6, -4, 3, 1], [1, 2, 3, 4, 5], [false, false], .oneWay [1, 2, 4, 5]⟩,
  -- GfdCbAe
  ⟨[7, -6, -4, 3, -2, 1, -5], [4, -6, -2, 7, -3, -5, 1], [1, 2, 3, 4, 5], [false, true, true, false, false, true], .oneWay [1, 2, 3, 4]⟩,
  -- GfdCbEA
  ⟨[7, -6, -4, 3, -2, 5, 1], [7, -2, -6, 5, -4, 1, 3], [1, 2, 3, 4, 7], [true, true], .oneWay [1, 2, 4, 5]⟩,
  -- GfdeCbA
  ⟨[7, -6, -4, -5, 3, -2, 1], [7, -6, -4, -5, 3, -2, 1], [1, 4, 5, 7], [], .roundTrip []⟩]

set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

def inputs := witnesses.map Cert.row

theorem verified : witnesses.all check = true := by decide +kernel

theorem coverage : required.all (fun p => inputs.contains p) = true := by decide +kernel

theorem distinctCount :
    inputs.length = 71 ∧ inputs.eraseDups.length = 71 ∧
    inputs.all (fun p => required.contains p) = true ∧
    ([4,5,6,7].map fun n => (inputs.filter fun p => p.length == n).length) = [5,14,28,24] :=
  by decide +kernel

def roundTrip (c : Cert) : Bool :=
  match c.evidence with
  | .oneWay _ => false
  | .roundTrip _ => true

def radius (c : Cert) : Nat :=
  match c.evidence with
  | .oneWay _ => c.backward.length
  | .roundTrip f => max c.backward.length f.length

def stats (cs : List Cert) : Nat × Nat := (cs.length, (cs.map radius).foldl max 0)

theorem splitCount :
    stats (witnesses.filter roundTrip) = (30,12) ∧
    stats (witnesses.filter fun c => !roundTrip c) = (41,8) := by decide +kernel

theorem allPass (p : Row) (hp : p ∈ required) : Passes p := by
  have h := List.all_eq_true.mp coverage p hp
  have hi : p ∈ inputs := by simpa using h
  obtain ⟨c, hc, he⟩ := List.mem_map.mp hi
  rw [← he]
  exact check_passes (List.all_eq_true.mp verified c hc)


/-- The explicit patterns used in §§11–12. -/
theorem explicitPatterns {p : Row} (hp : p ∈ base) : Passes p :=
  allPass p (by simp [required, hp])

/-- The unlisted single-insertion case in part (1) of Finite check 33. -/
theorem insertOnePasses {i j : Nat} {s : Bool}
    (hi : i ∈ indices 5) (hj : j ∈ indices 5)
    (hboundary : (!s || ((i == 5) == (j == 5))) = true)
    (hunlisted : cells.contains ⟨i,j,s⟩ = false) :
    Passes (insertOne separated ⟨i,j,s⟩) := by
  apply allPass
  have hs : s ∈ [false, true] := by cases s <;> simp
  have h : insertOne separated ⟨i,j,s⟩ ∈ singles := by
    apply List.mem_flatMap.mpr
    refine ⟨i, hi, List.mem_flatMap.mpr ⟨j, hj, ?_⟩⟩
    exact List.mem_filterMap.mpr ⟨s, hs, by simp [hboundary, hunlisted]⟩
  simp [required, h]

/-- Parts (2) and (3) of Finite check 33. The hypothesis 'needed'
    uses both independent tie priorities, including when i = j. -/
theorem insertTwoPasses {i j : Nat} {a b : Cell} {up lo : Bool}
    (hi : (i,a) ∈ (List.range cells.length).zip cells)
    (hj : (j,b) ∈ (List.range cells.length).zip cells)
    (needed : needsTest i j a b up lo = true) :
    Passes (insertTwo a b up lo) := by
  apply allPass
  have hu : up ∈ [false, true] := by cases up <;> simp
  have hl : lo ∈ [false, true] := by cases lo <;> simp
  have h : insertTwo a b up lo ∈ doubles := by
    apply List.mem_flatMap.mpr
    refine ⟨(i,a), hi, ?_⟩
    apply List.mem_flatMap.mpr
    refine ⟨(j,b), hj, ?_⟩
    apply List.mem_flatMap.mpr
    exact ⟨up, hu, List.mem_filterMap.mpr ⟨lo, hl, by simp [needed]⟩⟩
  simp [required, h]

end Qwe.Local
