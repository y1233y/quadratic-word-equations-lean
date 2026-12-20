import Qwe.ReturnTemplate

/-! Exhaust the one- and two-variable extensions of the five-name
projection. Successful local tests have certified paths. Every other
choice either lies in the trailing positive cell or agrees with the
8 by 8 model, including diagonal entries for repeated cells. -/
namespace Qwe.Rauzy.Return.Template
open Local

def anchors : List Nat := [0,1,2,3,4]

def fixed (i : Nat) := i == 1 || i == 3

def anchor (i : Nat) : Nat :=
  match i with
  | 0 => 1
  | 1 => 3
  | 2 => 4
  | 3 => 3
  | _ => 7

def label (c : Local.Cell) :=
  ([2,3,4,3,3,4,3,6,5,8,0] : List Nat)[Local.cells.idxOf c]?.getD 0

def add (l : List Nat) (n x : Nat) := l.take n ++ x :: l.drop n

def signs (c w : Local.Cell) (i : Nat) :=
  if i = 6 then !w.plus else if i = 5 then !c.plus else fixed i

def read (u v : List Nat) (f : Nat → Bool) : Local.Row :=
  v.map fun i => if f i then -Int.ofNat (u.idxOf i+1) else Int.ofNat (u.idxOf i+1)

def one (c : Local.Cell) :=
  read (add anchors c.up 5) (add anchors.reverse c.lo 5) (signs c c)

def two (c w : Local.Cell) (a b : Bool) :=
  read (add (add anchors c.up 5) (w.up + a.toNat) 6)
       (add (add anchors.reverse c.lo 5) (w.lo + b.toNat) 6) (signs c w)

def options : List Local.Cell :=
  (Local.indices 5).flatMap fun i =>
    (Local.indices 5).flatMap fun j => [⟨i,j,true⟩,⟨i,j,false⟩]

def firstCheck (c : Local.Cell) :=
  (c.plus && ((c.up == 5) != (c.lo == 5))) ||
    Local.singles.contains (one c) ||
    (Local.cells.contains c && (label c ≤ 8) && ((!c.plus) == entry (label c) (label c)) &&
      anchors.all fun i => ((decide (i < c.up)) ^^ (decide (4-i < c.lo))) ==
        entry (anchor i) (label c))

def fits (i j : Nat) (a : Bool) :=
  if a then decide (i ≤ j) else decide (j ≤ i)

def doubleCheck (c w : Local.Cell) :=
  [false,true].all fun a => [false,true].all fun b =>
    !(fits c.up w.up a && fits c.lo w.lo b) ||
      (label c == 0 && label w == 0) ||
      ((a ^^ b) == entry (label c) (label w)) ||
      Local.doubles.contains (two c w a b)

theorem anchors_checked : anchors.all (fun i => anchors.all fun j =>
    entry (anchor i) (anchor j) == (if i = j then fixed i else true)) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 24000000 in
theorem singles_checked : options.all firstCheck = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 32000000 in
theorem doubles_checked : Local.cells.all (fun c => Local.cells.all (doubleCheck c)) = true :=
  by decide +kernel

end Qwe.Rauzy.Return.Template
