import Qwe.SevenInduction

/-! Transport of directed gap indices on a common frame. Only the
undirected index is used to compare parities. A slot still determines
the full oriented contents of its block in the lift. -/
namespace Qwe.Rauzy.Seven
open Diagram Parity
variable {s t : State} {l r : Tag}

private theorem mem_indices (h : Parity.Stable l) (m : Place) (z : Point) (i : Nat) (u : Row) :
    i ∈ (gaps m z u).map (fun e => l e.2.2) ↔ i ∈ tags l u := by
  induction u with
  | nil => simp [gaps,tags]
  | cons x u ih =>
    rw [gaps,List.map_append,List.mem_append,ih]
    simp [both,tags,h _]

private theorem same_indices {m n : Place} {z : Point} {u v : Row}
    (h : Parity.Stable l) (p : (gaps m z u).Perm (gaps n z v))
    (nd : (tags l u).Nodup) (nd' : (tags l v).Nodup) : (tags l u).Perm (tags l v) := by
  apply (List.perm_ext_iff_of_nodup nd nd').mpr
  intro i
  rw [←mem_indices h m z,←mem_indices h n z]
  exact (p.map _).mem_iff

theorem PairOn.transport (c : PairOn l r s t) : Parity.Transport l r s t := by
  obtain ⟨_,_,_,_,d,e⟩ := c.shared
  exact ⟨same_indices c.stable (d.top.trans e.top.symm) c.left.1 c.right.1,
    same_indices c.stable' (d.bottom.trans e.bottom.symm) c.left.2 c.right.2⟩

theorem PairOn.reduction (c : PairOn slotTag slotTag s t) (d : Expansion)
    (perm : (names s.1).Perm (names t.1))
    (x : Slots s.1 ∧ Slots s.2) (y : Slots t.1 ∧ Slots t.2) :
    Reduction d slotTag slotTag s t :=
  ⟨c,perm,c.transport,⟨_,slots_read d x.1,slots_read d y.1⟩,
    ⟨_,slots_read d x.2,slots_read d y.2⟩⟩

/-- With one common table, both projected endpoints may still require
a trip to Q. The lifted paths cost at most the same absolute constant. -/
theorem common_seven_iff {u v : State} {d : Expansion}
    (c : PairOn l r (expandState d u) (expandState d v))
    (small : PairOn slotTag slotTag u v) (n : u.1.length = 7)
    (x : Marked.seven u) (y : Marked.seven v) (perm : (names u.1).Perm (names v.1))
    (us : Slots u.1 ∧ Slots u.2) (vs : Slots v.1 ∧ Slots v.2) :
    I l r (expandState d u) = I l r (expandState d v) ↔
      Cost (SmallSize.bound 7) (expandState d u) (expandState d v) ∧
      Cost (SmallSize.bound 7) (expandState d v) (expandState d u) := by
  constructor
  · intro eq
    have low := (small.reduction d perm us vs).parity c eq
    obtain ⟨left,right⟩ := (on_seven_iff small n x y).mp low
    exact ⟨left.expand small.first.1 c.first.1 c.second.1,
      right.expand small.second.1 c.second.1 c.first.1⟩
  · exact fun pair => pair.1.interleaved c.first.1 c.stable c.stable' c.left

end Qwe.Rauzy.Seven
