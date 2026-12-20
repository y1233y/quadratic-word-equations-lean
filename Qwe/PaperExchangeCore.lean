import Std

/-!
Numbered points for Appendix A.2. The low nibble of a point map
is its value at 0. In particular we never identify states by a
permutation of the points, even when their normalized rows agree.
An edge uses its two endpoints, smaller in the low nibble.
-/
namespace Qwe.PaperExchange

def atPt (f i : Nat) := (f >>> (4*i)) &&& 15
def pair (x y : Nat) := (x <<< (4*y)) ||| (y <<< (4*x))
def lo (e : Nat) := e &&& 15
def hi (e : Nat) := e >>> 4
def edge (x y : Nat) := min x y + 16 * max x y
def edges (n : Nat) : List Nat :=
  (List.range (2*n)).flatMap fun y => (List.range (y-1)).map fun t => 16*y + (t+1)

def pack : List Nat → Nat
  | [] => 0
  | i::l => i + 16 * pack l

def joins : List Nat → Nat
  | [] => 0
  | e::l => pair (lo e) (hi e) ||| joins l

/-- A numbered diagram of type (k,n−k), or (n) if k=n. -/
structure Board where
  n : Nat
  t : Nat
  b : Nat

def board (n k : Nat) : Board :=
  let u := List.range (2*n)
  let t := pack (u.map fun i => i ^^^ 1)
  let b := pack (u.map fun i =>
    if i % 2 = 0 then
      if i = 0 then 2*k-1 else if i = 2*k then 2*n-1 else i-1
    else if i+1 = 2*k then 0 else if i+1 = 2*n then 2*k else i+1)
  ⟨n,t,b⟩

/-- The state is (L,a), packed as 16 L + a. Swapping rows replaces
(0,b),(a,h) by (0,a),(b,h) and exchanges the two exits. -/
def swap (s : Nat) : Nat :=
  let a := lo s
  let l := hi s
  let b := lo l
  let h := atPt l a
  let m := l ^^^ pair 0 b ^^^ pair a h ^^^ pair 0 a ^^^ pair b h
  16*m+b

/-- Lemma 13, with 0 reserved for the excluded move to equal heads. -/
def slide (t s : Nat) : Nat :=
  let x := atPt (hi s) (atPt t (lo s))
  if x = 0 then 0 else 16*hi s+x

def move (c : Board) (s : Nat) (lowerWins : Bool) :=
  if lowerWins then slide c.t s else swap (slide c.b (swap s))

def replay (c : Board) : Nat → List Bool → Nat
  | s, [] => s
  | s, b::bs => let u := move c s b
                if u = 0 then 0 else replay c u bs

inductive Path (c : Board) : Nat → Nat → Prop where
  | refl (x) : Path c x x
  | cons {x y z} (b : Bool) : move c x b = y → y ≠ 0 → Path c y z → Path c x z

theorem Path.trans {c : Board} {x y z} (p : Path c x y) (q : Path c y z) :
    Path c x z := by
  induction p with
  | refl => exact q
  | cons b h ne _ ih => exact .cons b h ne (ih q)

theorem replay_sound {c : Board} {x y : Nat} {bs} (h : replay c x bs = y) (ne : y ≠ 0) :
    Path c x y := by
  induction bs generalizing x with
  | nil => change x = y at h; subst y; exact .refl _
  | cons b bs ih =>
    simp only [replay] at h
    split at h
    · exact False.elim (ne h.symm)
    · exact .cons b rfl (by assumption) (ih h)

/-- Suppress the two endpoints of one pair. If the pair is an
edge of the current matching, suppression closes an alternating
cycle entirely on deleted points, and the whole projection fails. -/
def splice (m x y : Nat) :=
  let i := atPt m x
  let j := atPt m y
  m ^^^ pair x i ^^^ pair y j ^^^ pair i j

def contract : Board → List Nat → Option Board
  | c, [] => some c
  | c, e::es =>
    let x := lo e
    let y := hi e
    if atPt c.t x = y ∨ atPt c.b x = y then none else
    contract ⟨c.n-1, splice c.t x y, splice c.b x y⟩ es

/-- Start at z and follow top, bottom edges alternately, one
successive pair of points at a time. All invocations use a budget
at least the half-length of the actual cycle. -/
def circuit (t b z : Nat) : Nat → Nat → List Nat
  | 0, _ => []
  | i+1, x =>
    let y := atPt t x
    let w := atPt b y
    x :: y :: (if w = z then [] else circuit t b z i w)

def root (c : Board) := circuit c.t c.b 0 c.n 0

/-- A lift of the numbered four-name state of §8. -/
def liftP (u : List Nat) (o : Nat) : Nat :=
  let l := joins u ||| pair 0 (atPt o 1) ||| pair (atPt o 2) (atPt o 6) |||
    pair (atPt o 3) (atPt o 5) ||| pair (atPt o 4) (atPt o 7)
  16*l + atPt o 7

/-- Any common proper suffix of an extension of P consists solely
of deleted names. Scan backwards from the root, comparing the two
sets of variable endpoints after each new pair. -/
def noSuffix (t b j : Nat) : Nat → Nat → Nat → Nat → Nat → Bool
  | 0, _, _, _, _ => true
  | i+1, p, q, s, r =>
    let x := atPt t p
    let y := atPt b q
    let a := atPt j x
    let d := atPt j y
    if a = 0 ∨ d = 0 then true else
    let s' := s ||| pair x a
    let r' := r ||| pair y d
    s' != r' && noSuffix t b j i a d s' r'

def extension (c : Board) (u : List Nat) : Nat :=
  match contract c u with
  | none => 0
  | some d =>
    let os := root d
    if os.length == 8 && noSuffix c.t c.b (joins u) u.length 0 0 0 0
    then liftP u (pack os) else 0

def clear (c : Board) (u : List Nat) :=
  let j := joins u
  atPt j 1 == 0 && atPt j (lo c.b) == 0

def one (c : Board) (u : List Nat) : Bool :=
  match contract c u with
  | none => false
  | some d => (root d).length == 2*d.n

/-- Displayed word of §10.3. A true bit is a bottom win. -/
def entryMoves : List Bool :=
  [false,false,false,true,false,true,false,false,false,true,false,true,true,true]

theorem entry14 :
    let c := board 6 6
    let x := extension c [edge 1 6, edge 2 7]
    let y := extension c [edge 2 4, edge 8 10]
    entryMoves.length = 14 ∧ x ≠ 0 ∧ y ≠ 0 ∧ replay c x entryMoves = y := by
  decide +kernel

theorem entry_path : Path (board 6 6)
    (extension (board 6 6) [edge 1 6, edge 2 7])
    (extension (board 6 6) [edge 2 4, edge 8 10]) :=
  replay_sound entry14.2.2.2 entry14.2.2.1

end Qwe.PaperExchange
