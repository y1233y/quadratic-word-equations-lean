import Qwe.PaperExchangeResults
import Qwe.NearReplay
import Qwe.EquivalentExpand

/-! §§8.1 and 14.1. Read the ten points of the (4,1) diagram in
both rows, attaching a separate directed tag to each of the ten
gaps. The paths through the representative of Finite check 23(1)
on the numbered diagram are reused, with the same winning rows. -/
namespace Qwe.Rauzy.Near.Type41
open Qwe.PaperExchange
set_option maxRecDepth 12000
set_option maxHeartbeats 6000000

/-- On the root cycle the initial top gaps of P start at 7,2,5,1
and the bottom ones at 1,6,3,7. The marker occupies the other
cycle (8,9) and is read from 8 to 9 in the positive direction. -/
def gap (lower : Bool) (x : Nat) : Signed.Row :=
  let starts := if lower then [(7,5),(8,6),(6,7),(3,8),(1,9)]
                else [(7,0),(8,1),(2,2),(5,3),(1,4)]
  let board := five4.c
  let y := atPt (if lower then board.b else board.t) x
  let e := (starts.find? fun p => p.1 == x || p.1 == y).getD (0,10)
  [(.con e.2, e.1 != x)]

/-- Column x→y contributes the name {x,y}, read in increasing
point order for its reference direction, and the gap leaving y. -/
def traverse (lower : Bool) (edges matching : Nat) : Nat → Nat → Nat → Row
  | 0, _, _ => []
  | n+1, x, y =>
    let u := atPt edges y
    ⟨edge x y,decide (x > y),gap lower y⟩ :: traverse lower edges matching n u (atPt matching u)

def read (s : Nat) : State :=
  let a := lo s
  let l := hi s
  let h := atPt l a
  let b := lo l
  (traverse false five4.c.t (hi (PaperExchange.swap s)) 5 h a,
   traverse true five4.c.b l 5 h b)

/-- Match variables by position in the upper row. Require equality
of the entire transformed rows, including every directed gap. -/
def relabel (s t : State) (i : Nat) := (names t.1)[(names s.1).idxOf i]?.getD 0
def reverseName (s t : State) (i : Nat) := signAt s.1 i != signAt t.1 (relabel s t i)
def wellFormed (s : State) := decide ((names s.1).Nodup) && (names s.1).isPerm (names s.2)
def agreesUpToNames (s t : State) :=
  wellFormed s && wellFormed t && decide (rename (relabel s t) (reverseName s t) s = t)

theorem agreesUpToNames_sound {s t : State} (m : agreesUpToNames s t = true) : Equivalent s t := by
  simp only [agreesUpToNames,wellFormed,Bool.and_eq_true,decide_eq_true_eq,List.isPerm_iff] at m
  have h : Valid (rename (relabel s t) (reverseName s t) s) := by rw [m.2]; exact m.1.2
  have e := Lift.local_equiv (s := s) m.1.1 h
  rw [m.2] at e
  exact e

/-- The single representative from the verified (4,1) search.
Index 0 in its orbit is the sentinel for an excluded move. -/
def anchor := edge 2 8
def chart := five4.region anchor

def follows (u : Nat) (b : Bool) :=
  let v := PaperExchange.move five4.c u b
  match Replay.step (read u) b with
  | none => v == 0
  | some t => v != 0 && agreesUpToNames t (read v)

def inspect (i : Nat) :=
  let u := chart.state i
  u != 0 && wellFormed (read u) && follows u false && follows u true

/-- Batches keep the peak kernel memory independent of the total
number of cells. Index 0 is deliberately excluded. -/
def batch (k : Nat) := (List.range 16).all fun j => inspect (16*k+1+j)

private theorem batch0 : batch 0 = true := by decide +kernel
private theorem batch1 : batch 1 = true := by decide +kernel
private theorem batch2 : batch 2 = true := by decide +kernel
private theorem batch3 : batch 3 = true := by decide +kernel
private theorem batch4 : batch 4 = true := by decide +kernel
private theorem batch5 : batch 5 = true := by decide +kernel
private theorem batch6 : batch 6 = true := by decide +kernel
private theorem batch7 : batch 7 = true := by decide +kernel
private theorem batch8 : batch 8 = true := by decide +kernel
private theorem batch9 : batch 9 = true := by decide +kernel
private theorem batch10 : batch 10 = true := by decide +kernel
private theorem batch11 : batch 11 = true := by decide +kernel
private theorem batch12 : batch 12 = true := by decide +kernel
private theorem batch13 : batch 13 = true := by decide +kernel
private theorem batch14 : batch 14 = true := by decide +kernel

private theorem batches (k : Nat) (h : k < 15) : batch k = true := by
  have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨
      k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 := by omega
  rcases this with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact batch0
  · exact batch1
  · exact batch2
  · exact batch3
  · exact batch4
  · exact batch5
  · exact batch6
  · exact batch7
  · exact batch8
  · exact batch9
  · exact batch10
  · exact batch11
  · exact batch12
  · exact batch13
  · exact batch14

theorem chart_size : chart.size = 240 := by decide +kernel

theorem inspect_all (i : Nat) (lo : 0 < i) (hi : i ≤ chart.size) : inspect i = true := by
  rw [chart_size] at hi
  have b := batches ((i-1)/16) (by omega)
  have t := List.all_eq_true.mp b ((i-1)%16) (List.mem_range.mpr (by omega))
  rwa [show 16*((i-1)/16)+1+(i-1)%16 = i by omega] at t

end Qwe.Rauzy.Near.Type41
