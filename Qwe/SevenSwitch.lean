import Qwe.PaperDiagramCount
import Qwe.SixDisplays
import Qwe.SevenSlots

/-! The parity choice in exchanges through six names. If the two
six-name displays expand onto the given seven-name diagram, one of
them works in both directions. The construction of the common
expansion from a pair of geometric deletions is in EightBridge. -/
namespace Qwe.Rauzy.Seven
open Diagram Inversion Parity Promote

variable {s t : State} {l r : Tag}

/-- Transfer the single-cycle condition across any common display,
without a reachability hypothesis. -/
theorem PairOn.one (c : PairOn l r s t) (one : Marked.cycles s = 1) :
    Marked.cycles t = 1 := by
  obtain ⟨F,m,n,reg,d,e⟩ := c.shared
  rw [count_classes c.first d reg] at one
  rwa [count_classes c.second e reg]

theorem restore_base {u : State} {d : Expansion} (q : Marked.Q s)
    (c : PairOn l r s (expandState d u)) (vu : Proper u) (b : Base u) :
    Marked.Q (expandState d u) := by
  have vt := c.second
  have base := (Emb.expand vu vt.1).base vu b
  exact ⟨vt,c.same_size.symm.trans q.2.1,c.one q.2.2.1,
    (visible_of_base vt base).projects vt.1 vt.2.1⟩

end Qwe.Rauzy.Seven

namespace Qwe.Rauzy.SixDisplays
open Parity Seven
variable {s : State} {d : Expansion} {l r : Tag} {k : Nat}

def restored (d : Expansion) (k : Nat) (i : Bool) := expandState d (witness k i)

/-- The two alternatives have opposite parity even after reinsertion
of a pair, including all signs and both directions of each label. -/
theorem restored_opposite (lo : 2 ≤ k) (hi : k ≤ 6)
    (same : ∀ i, PairOn l r s (restored d k i)) :
    I l r (restored d k false) ≠ I l r (restored d k true) := by
  obtain ⟨small,_,_,_,_,_,diff⟩ := opposite k lo hi
  have a := same false
  have b := same true
  have ns : (names (witness k false).1).Perm (names (witness k true).1) := by
    change List.Perm [1,2,3,4,5,6] [1,2,3,4,5,6]
    exact .rfl
  have red := small.reduction d ns (verified k lo hi false).slots (verified k lo hi true).slots
  exact fun h => diff ((equal_iff small.first.1 small.second.1 a.second.1 b.second.1
    small.left a.right b.right a.stable a.stable' red.common).mp h)

/-- Only the common labeled display is required. The two projected
targets need no input certificates for parity, Q, or paths. -/
theorem choose (lo : 2 ≤ k) (hi : k ≤ 6) (q : Marked.Q s)
    (same : ∀ i, PairOn l r s (restored d k i)) :
    ∃ i, Marked.Q (restored d k i) ∧
      Cost (SmallSize.bound 7) s (restored d k i) ∧
      Cost (SmallSize.bound 7) (restored d k i) s := by
  have diff := restored_opposite lo hi same
  have hit : ∃ i, I l r s = I l r (restored d k i) := by
    by_cases h : I l r s = I l r (restored d k false)
    · exact ⟨false,h⟩
    · refine ⟨true,?_⟩
      unfold I at diff h ⊢
      omega
  obtain ⟨i,h⟩ := hit
  have v := verified k lo hi i
  have b := restore_base q (same i) v.proper v.base
  exact ⟨i,b,bases (same i) h q b,bases (same i).symm h.symm b q⟩

/-- Lifting the chosen route restores the other hidden names without
increasing the run bound. -/
theorem choose_lift (lo : 2 ≤ k) (hi : k ≤ 6) (q : Marked.Q s)
    (same : ∀ i, PairOn l r s (restored d k i)) (z : Expansion)
    (v : Valid (expandState z s)) (w : ∀ i, Valid (expandState z (restored d k i))) :
    ∃ i, Marked.Q (restored d k i) ∧
      Cost (SmallSize.bound 7) (expandState z s) (expandState z (restored d k i)) ∧
      Cost (SmallSize.bound 7) (expandState z (restored d k i)) (expandState z s) := by
  obtain ⟨i,b,a,c⟩ := choose lo hi q same
  exact ⟨_,b,a.expand q.1.1 v (w i),c.expand b.1.1 (w i) v⟩

end Qwe.Rauzy.SixDisplays
