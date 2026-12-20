import Qwe.PaperType41Paths
import Qwe.NearFrame

/-! §14.1. Specialize the (4,1) part of Finite check 23 to the
first marker. A private tag on each directed gap permits lifting
with every omitted pair fixed. -/
namespace Qwe.Rauzy.Near.Five
open Marked Markers Chains.Distribution

def tag (i : Nat) (r := false) : Signed.Row := [(.con i,r)]
def cell (i : Nat) (s : Bool) (g : Nat) (r := false) : Cell := ⟨i,s,tag g r⟩

/-- Name 1 is followed by the marker. Its two labels are 1 and 6.
For a negative chain the marker occurs in reverse below. -/
def onA (r : Bool) : State :=
  ([cell 1 false 1 r,cell 0 false 0,cell 2 false 2,cell 3 false 3,cell 4 false 4],
   [cell 4 false 9,cell 2 true 7,cell 3 true 8,cell 1 false 6 r,cell 0 false 5])

def onB : State :=
  ([cell 0 false 0,cell 1 false 1,cell 2 false 2,cell 3 false 3,cell 4 false 4],
   [cell 4 false 9,cell 2 true 6 true,cell 1 true 7,cell 3 true 8,cell 0 false 5])

def onC : State :=
  ([cell 0 false 0,cell 2 false 2,cell 1 false 1,cell 3 false 3,cell 4 false 4],
   [cell 4 false 9,cell 2 true 7,cell 3 true 6 true,cell 1 true 8,cell 0 false 5])

section
open Qwe.PaperExchange
open Type41

/-- Contracting the chosen pair gives P on the root cycle, with
the two points 8,9 forming the marker. Verify both membership in
the numbered table and the full directed reading. -/
def presents (i : Nat) (s : State) : Bool :=
  (edges 5).contains i && five4.state i != 0 &&
    agreesUpToNames (Type41.read (five4.state i)) s

private theorem identify {i : Nat} {s : State} (h : presents i s = true) :
    five4.Valid i ∧ Equivalent (Type41.read (five4.state i)) s := by
  simp only [presents,Bool.and_eq_true,List.contains_iff_mem,bne_iff_ne] at h
  exact ⟨h.1,agreesUpToNames_sound h.2⟩

theorem exchange_of_table {i j : Nat} {s t : State}
    (a : presents i s = true) (b : presents j t = true)
    (le : price i j ≤ 33) : Cost 33 s t := by
  obtain ⟨v,e⟩ := identify a
  obtain ⟨w,f⟩ := identify b
  exact ((Type41.exchange v w).equiv e f).mono le

/-- In A, delete the noninitial variable, joining 9 to 7, or 8
to 7 after reversing the marker. In B and C one can delete the
first variable, joining 6 or 3 to 8. -/
private theorem a : presents (edge 7 9) (onA false) = true := by decide +kernel
private theorem a' : presents (edge 7 8) (onA true) = true := by decide +kernel
private theorem b : presents (edge 6 8) onB = true := by decide +kernel
private theorem c : presents (edge 3 8) onC = true := by decide +kernel

theorem toB : Cost 33 (onA false) onB :=
  exchange_of_table a b (by decide +kernel)

theorem toC : Cost 33 (onA false) onC :=
  exchange_of_table a c (by decide +kernel)

theorem fromB : Cost 33 onB (onA false) :=
  exchange_of_table b a (by decide +kernel)

theorem fromC : Cost 33 onC (onA false) :=
  exchange_of_table c a (by decide +kernel)

theorem flip : Cost 33 (onA false) (onA true) :=
  exchange_of_table a a' (by decide +kernel)

end

private theorem sub {e : Expansion} {w : Row} : (names w).Sublist (names (expandRow e w)) := by
  induction w with
  | nil => exact .slnil
  | cons c w ih =>
    simp only [expandRow_cons,enlarge,names,List.map_append,List.map_cons]
    exact (ih.trans (List.sublist_append_right ..)).cons_cons _

def actual (f : Nat → Nat) (e : Expansion) (s : State) :=
  expandState e (rename f (fun _ => false) s)

theorem lift {s t : State} {f : Nat → Nat} {e : Expansion}
    (p : Cost 33 s t) (v : Valid s) (w : Valid t)
    (a : Valid (actual f e s)) (b : Valid (actual f e t)) :
    Cost 33 (actual f e s) (actual f e t) := by
  have small (u : State) (h : Valid u) (g : Valid (actual f e u)) :
      Valid (rename f (fun _ => false) u) := by
    refine ⟨List.Nodup.sublist sub g.1,?_⟩
    simp only [rename,names_paint]
    exact h.2.map _
  have s' := small _ v a
  have t' := small _ w b
  exact (p.equiv (Lift.local_equiv v s') (Lift.local_equiv w t')).expand s' a b

theorem va (r) : Valid (onA r) := by
  simp [Valid,onA,names,cell,List.perm_iff_count,List.count_cons]; intro i; omega
theorem vb : Valid onB := by
  simp [Valid,onB,names,cell,List.perm_iff_count,List.count_cons]; intro i; omega
theorem vc : Valid onC := by
  simp [Valid,onC,names,cell,List.perm_iff_count,List.count_cons]; intro i; omega

end Qwe.Rauzy.Near.Five
