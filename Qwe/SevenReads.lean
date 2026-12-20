import Qwe.SevenSlots

/-! In a common diagram a distinct, reversal-invariant label for each
gap on its side suffices to identify the oriented contents of every
block. The labels need not be the auxiliary constants from projection. -/
namespace Qwe.Rauzy.Seven
open Diagram Parity
variable {l r : Tag} {s t : State} {u v : Row} {m n : Place} {z : Point}

private theorem gap_cases (m : Place) (z : Point) (g : Signed.Row) (u : Row) :
    g ∈ (gaps m z u).map (fun e => e.2.2) ↔
    ∃ x ∈ u, g = x.gap ∨ g = Signed.bar x.gap := by
  induction u with
  | nil => simp [gaps]
  | cons x u ih =>
    rw [gaps,List.map_append,List.mem_append,ih]
    simp [both,or_assoc]

private theorem references (d : Expansion) (nd : (tags l u).Nodup) :
    ∃ tab : Nat → Contents, ∀ x ∈ u, d.fill x.gap = tab (l x.gap) := by
  induction u with
  | nil => exact ⟨fun _ => d.fill [],by simp⟩
  | cons x u ih =>
    obtain ⟨fresh,rest⟩ := List.nodup_cons.mp nd
    obtain ⟨f,h⟩ := ih rest
    refine ⟨fun i => if i = l x.gap then d.fill x.gap else f i,?_⟩
    intro y my
    rcases List.mem_cons.mp my with rfl|m
    · exact (ite_eq_left rfl).symm
    · have ne : l y.gap ≠ l x.gap := fun e =>
        fresh (List.mem_map.mpr ⟨y,m,e⟩)
      exact (h y m).trans (ite_eq_right ne).symm

theorem common_reads (d : Expansion) (st : Parity.Stable l) (nd : (tags l u).Nodup)
    (p : (gaps m z u).Perm (gaps n z v)) :
    ∃ tab, Reads d l tab u ∧ Reads d l tab v := by
  obtain ⟨tab,h⟩ := references d nd
  refine ⟨tab,fun x hx => .inl (h x hx),?_⟩
  intro y my
  have hit := (gap_cases n z y.gap v).mpr ⟨y,my,.inl rfl⟩
  obtain ⟨x,mx,eq⟩ := (gap_cases m z y.gap u).mp ((p.map _).mem_iff.mpr hit)
  rcases eq with e|e
  · exact .inl (by rw [e,h x mx])
  · exact .inr (by rw [e,d.reverse,st _,h x mx])

/-- On a common labeled frame with common variable names, any common
expansion is compatible with the parity calculation of §9.1. -/
theorem PairOn.reduction_any (c : PairOn l r s t) (d : Expansion)
    (perm : (names s.1).Perm (names t.1)) : Reduction d l r s t := by
  obtain ⟨_,_,_,_,a,b⟩ := c.shared
  exact ⟨c,perm,c.transport,
    common_reads d c.stable c.left.1 (a.top.trans b.top.symm),
    common_reads d c.stable' c.left.2 (a.bottom.trans b.bottom.symm)⟩

end Qwe.Rauzy.Seven
