import Qwe.PaperExchange
import Qwe.EightReady
import Qwe.PaperPointCommon

/-! Appendix A.2. The two rooted spanning trees of common lifts.
For each nonroot node we keep the overlap with its parent, oriented as
in the table. At the root we use an overlap with a child. A witness
includes the signed reading of the common lift on the original points.
Both deletions are read on this very same eight-name state. -/
namespace Qwe.Rauzy.EightPairs.Panel
open Qwe.PaperExchange Qwe.PaperExchange.Overlap Diagram Seven Parity Select Promote

def point (i : Nat) : Point := some (i,false)
def next (k i : Nat) : Nat :=
  if i+1 = 2*k then 0 else if i+1 = 16 then 2*k else i+1
def arc (k i : Nat) := both (point i) (point (next k i)) [(.con i,false)]
def frame (k : Nat) : Frame :=
  ⟨point 0,[0,2,4,6,8,10,12,14].flatMap (arc k),
    [1,3,5,7,9,11,13,15].flatMap (arc k)⟩

structure Sample where
  src : Nat
  dst : Nat
  triple : List Nat
  code : Nat
  ends : List (Nat × Nat)
  bottom : List Int
  i : Nat
  j : Nat
  a : Nat
  b : Nat

abbrev Rows := Nat → Sample

def pairOf (u : Nat) : EightPairs.Pair := (lo (u/2),hi (u/2))
def pin (w : Sample) (i : Nat) (b : Bool) :=
  let z := w.ends[i-1]?.getD (0,0)
  if b then max z.1 z.2 else min z.1 z.2

def place (w : Sample) : Place := fun i b => point (pin w i b)
def cell (w : Sample) (k : Nat) (bottom : Bool) (x : Int) : Cell :=
  let z := w.ends[x.natAbs-1]?.getD (0,0)
  let sign := decide (x < 0) != decide (z.2 < z.1)
  let start := pin w x.natAbs (!sign)
  let back := (decide (start % 2 = 1)) != bottom
  let prev := if start = 0 then 2*k-1 else if start = 2*k then 15 else start-1
  ⟨x.natAbs,sign,[(.con (if back then prev else start),back)]⟩

def state (k : Nat) (w : Sample) : State :=
  ⟨[1,2,3,4,5,6,7,8].map (cell w k false),w.bottom.map (cell w k true)⟩

def checkRows (s : State) :=
  decide ((names s.1).Nodup ∧ (names s.1).Perm (names s.2) ∧ 1 < s.1.length) &&
  ((List.range s.1.length).all fun j => j == 0 ||
    decide (¬ ((names s.1).take j).Perm ((names s.2).take j)))

local instance (s : State) (i : Nat) : Decidable (Select.Neg s i) := by
  unfold Select.Neg
  infer_instance

local instance (s : State) (i : Nat) : Decidable (Both s i) := by
  unfold Both Select.Other Select.Mem Left Right
  infer_instance

def checkErase (s : State) (w : Sample) (u i : Nat) :=
  let e := pairOf u
  let t := eraseOne s i
  let a := w.a
  let b := w.b
  decide (i ∈ names s.1 ∧ i ≠ X s ∧ i ≠ Y s) &&
    (pin w i false == e.1 && pin w i true == e.2) &&
    checkRows t &&
    decide (¬ Neg t (X t) ∧ ¬ Neg t (Y t) ∧ Both t a ∧ Both t b ∧
      Neg t a ∧ Neg t b ∧ U t a < U t b ∧ V t a < V t b)

def num (p : Point) := (p.getD (0,false)).1

/-- Validate the ordered pair of seven-name presentations that
produced this tree edge. The code is their common lift (L,a). -/
def checkEdge (g : Overlap.Table) (w : Sample) :=
  let e := w.src/2
  let f := w.dst/2
  let o := PaperExchange.pack (numbering g.c e)
  let t := canon w.triple
  let moved := t.map (globalEdge o)
  let h := e :: moved
  let p := numbering g.c f
  let b := canon ((h.erase f).map (localEdge p))
  (anchors (w.src%2)).contains w.triple && moved.contains f &&
    g.eligible t && g.top.col t == w.src%2+1 && g.eligible b &&
    g.top.col b == w.dst%2+1 && w.code != 0 &&
    Overlap.lift o e (extension g.top.c t) == w.code &&
    Overlap.lift (PaperExchange.pack p) f (extension g.top.c b) == w.code &&
    extension g.c h == w.code

def checkReading (k : Nat) (w : Sample) :=
  let s := state k w
  let m := place w
  let F := frame k
  decide (initial m F.root s.1 = initial m F.root s.2) &&
    decide ((gaps m F.root s.1).Perm F.top) && decide ((gaps m F.root s.2).Perm F.bottom) &&
    lo w.code == num (Diagram.front m F.root s.1) &&
    F.points.all (fun x => atPt (hi w.code) (num x) == num (L F m s x))

def test (g : Overlap.Table) (u : Nat) (w : Sample) :=
  let s := state g.k w
  let conn := fun a b => u == a && (g.d u == 0 || g.prev u == b)
  decide (g.d u ≤ 8 ∧ Admissible g.k (pairOf w.src) ∧ Admissible g.k (pairOf w.dst)) &&
  (conn w.src w.dst || conn w.dst w.src) &&
  checkEdge g w && checkReading g.k w && checkRows s &&
  checkErase s w w.src w.i && checkErase s w w.dst w.j &&
  decide ((tags slotTag s.1).Nodup ∧ (tags slotTag s.2).Nodup) &&
  direct slotTag slotTag s == g.color u

def Checked (g : Overlap.Table) (rows : Rows) := ∀ u ∈ g.nodeList, test g u (rows u) = true

end Qwe.Rauzy.EightPairs.Panel
