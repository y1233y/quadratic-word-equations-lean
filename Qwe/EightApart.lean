import Qwe.EightLift

/-! Each of the two numbering intervals lies on a single alternating
cycle. Two disconnected points away from the root and its neighbours
therefore supply a candidate in increasing order. -/
namespace Qwe.Rauzy.EightPairs
open Diagram

variable {F : Frame} {p : Nat → Point} {k i j : Nat} {x y : Point}

private theorem adjacent (c : Coordinates F 8 k p) (reg : Regular F)
    (lt : i+1 < 16) (wrap : i+1 ≠ 2*k) :
    Marked.Connected F (p i) (p (i+1)) := by
  have hi : i < 16 := by omega
  by_cases even : i % 2 = 0
  · obtain ⟨⟨a,b,g⟩,m,eq⟩ := List.mem_map.mp (c.mem hi)
    change a = p i at eq
    subst a
    have e : Diagram.T F (p i) = b := Splice.partner_of_mem reg.top m
    rw [c.top i hi,show T i = i+1 by simp [T,even]] at e
    rw [e]
    exact .edge (List.mem_append_left _ m)
  · obtain ⟨⟨a,b,g⟩,m,eq⟩ := List.mem_map.mp (reg.shared.mem_iff.mp (c.mem hi))
    change a = p i at eq
    subst a
    have e : Diagram.B F (p i) = b := Splice.partner_of_mem reg.bottom m
    have step : lower 8 k i = i+1 := by simp [lower,even,wrap,show i ≠ 15 by omega]
    rw [c.bottom i hi,step] at e
    rw [e]
    exact .edge (List.mem_append_right _ m)

private theorem interval (c : Coordinates F 8 k p) (reg : Regular F)
    (le : i ≤ j) (lt : j < 16) (side : j < 2*k ∨ 2*k ≤ i) :
    Marked.Connected F (p i) (p j) := by
  induction j with
  | zero =>
    obtain rfl := Nat.eq_zero_of_le_zero le
    exact .self _
  | succ j ih =>
    by_cases same : i = j+1
    · rw [same]; exact .self _
    exact .trans (ih (by omega) (by omega) (by omega)) (adjacent c reg lt (by omega))

private theorem candidate_of_apart (c : Coordinates F 8 k p) (reg : Regular F)
    (lt : j < 16) (pos : 0 < i) (ij : i < j) (up : Avoid (i,j) 1)
    (dn : Avoid (i,j) (2*k-1)) (ne : ¬ Marked.Connected F (p i) (p j)) :
    Candidate k (i,j) := by
  have separate : ¬(j < 2*k ∨ 2*k ≤ i) := fun h =>
    ne (interval c reg (Nat.le_of_lt ij) lt h)
  have small : k ≠ 8 := by omega
  refine ⟨⟨pos,ij,lt,fun eq => up.1 (Prod.mk.inj eq).1,?_⟩,up,dn⟩
  rw [ite_eq_right small]
  exact ⟨show i < 2*k by omega,show 2*k ≤ j by omega⟩

theorem Coordinates.apart (c : Coordinates F 8 k p) (reg : Regular F)
    (_lo : 2 ≤ k) (_hi : k ≤ 8) (hx : x ∈ F.points) (hy : y ∈ F.points)
    (ax : x ≠ F.root ∧ x ≠ Diagram.T F F.root ∧ x ≠ Diagram.B F F.root)
    (ay : y ≠ F.root ∧ y ≠ Diagram.T F F.root ∧ y ≠ Diagram.B F F.root)
    (ne : ¬ Marked.Connected F x y) :
    ∃ e, Candidate k e ∧ Seven.EitherOrder x y (p e.1) (p e.2) := by
  obtain ⟨i,mi,rfl⟩ := c.preimage hx
  obtain ⟨j,mj,rfl⟩ := c.preimage hy
  have top : Diagram.T F F.root = p 1 := by rw [←c.root,c.top _ (by decide)]; rfl
  have bot : Diagram.B F F.root = p (2*k-1) := by rw [←c.root,c.bottom _ (by decide)]; rfl
  rw [top,bot,←c.root] at ax ay
  have ij : i ≠ j := by rintro rfl; exact ne (.self _)
  rcases Nat.lt_or_gt_of_ne ij with h|h
  · exact ⟨(i,j),candidate_of_apart c reg mj (Nat.pos_of_ne_zero (mt (congrArg p) ax.1)) h
      ⟨mt (congrArg p) ax.2.1,mt (congrArg p) ay.2.1⟩
      ⟨mt (congrArg p) ax.2.2,mt (congrArg p) ay.2.2⟩ ne,.inl ⟨rfl,rfl⟩⟩
  · exact ⟨(j,i),candidate_of_apart c reg mi (Nat.pos_of_ne_zero (mt (congrArg p) ay.1)) h
      ⟨mt (congrArg p) ay.2.1,mt (congrArg p) ax.2.1⟩
      ⟨mt (congrArg p) ay.2.2,mt (congrArg p) ax.2.2⟩ (fun h => ne (.symm h)),.inr ⟨rfl,rfl⟩⟩

end Qwe.Rauzy.EightPairs
