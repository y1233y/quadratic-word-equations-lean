import Qwe.PaperReturnCycles
import Qwe.ReturnClassify

/-! The five original names occupy positions 1,4,7,10,14 in the
expanded top row. The other ten positions are the cells of §11.3.
Number 16 temporarily denotes cell 10, the common suffix. -/
namespace Qwe.Rauzy.Return.Paper
open Select Template

def slotOf (i : Nat) := [1,4,7,10,14][i]?.getD 0
def cellOf (c : Local.Cell) :=
  [2,3,6,5,9,8,11,13,12,15,16][Local.cells.idxOf c]?.getD 0

def sign (i : Nat) := Negative.negative (forget fifteen) i

/-- Strict comparisons of two names in the oriented rows. Across cells
both orders are prescribed. Inside a cell there is just a parallel run,
ascending for positive names and descending for negative names. -/
def agrees (i j : Nat) (a b : Bool) : Bool :=
  if i = j then (i == 16) || ((a ^^ b) == sign i)
  else (a == decide (U fifteen i < U fifteen j)) &&
       (b == decide (V fifteen i < V fifteen j))

def basicCheck (i : Nat) :=
  (names fifteen.1).contains (slotOf i) && (fixed i == sign (slotOf i)) &&
  anchors.all (fun j => (i == j) ||
    agrees (slotOf i) (slotOf j) (decide (i < j)) (decide (j < i)))

def singleCheck (c : Local.Cell) :=
  (c.plus && ((c.up == 5) != (c.lo == 5))) ||
    Local.singles.contains (one c) ||
    (Local.cells.contains c && ((cellOf c == 16) || (names fifteen.1).contains (cellOf c))
      && ((!c.plus) == sign (cellOf c)) &&
      anchors.all fun i =>
        let a := decide (i < c.up)
        let b := decide (4-i < c.lo)
        agrees (slotOf i) (cellOf c) a b && agrees (cellOf c) (slotOf i) (!a) (!b))

def pairCheck (c w : Local.Cell) :=
  [false,true].all fun a => [false,true].all fun b =>
    !(fits c.up w.up a && fits c.lo w.lo b) ||
      agrees (cellOf c) (cellOf w) a b ||
      Local.doubles.contains (two c w a b)

set_option maxRecDepth 8192
set_option maxHeartbeats 32000000

theorem anchors_pass : anchors.all basicCheck = true := by decide +kernel
theorem single_pass : options.all singleCheck = true := by decide +kernel
theorem pair_pass : Local.cells.all (fun c => Local.cells.all (pairCheck c)) = true :=
  by decide +kernel

end Qwe.Rauzy.Return.Paper
