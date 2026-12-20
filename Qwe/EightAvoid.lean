import Qwe.EightLift

/-! Finding a spare pair in the eight-name diagram. In the smallest
root cycle the only eligible point on that cycle is number 2. When
the other cycle has just two points they form a single upper edge. -/
namespace Qwe.Rauzy.EightPairs
open Diagram
variable {F : Frame} {k : Nat} {p : Nat → Point}

private theorem choose_three (c : Coordinates F 8 k p) (reg : Regular F)
    (x y : Point) (a b d : Nat) (ab : a < b) (bd : b < d) (hi : d < 16) :
    ∃ i, (i = a ∨ i = b ∨ i = d) ∧ p i ≠ x ∧ p i ≠ y := by
  have neq (i j : Nat) (ij : i < j) (jhi : j < 16) : p i ≠ p j :=
    fun e => Nat.ne_of_lt ij ((c.inj reg (Nat.lt_trans ij jhi) jhi).mp e)
  have h := neq a b ab (Nat.lt_trans bd hi)
  have h' := neq b d bd hi
  have h'' := neq a d (Nat.lt_trans ab bd) hi
  by_cases ha : p a ≠ x ∧ p a ≠ y
  · exact ⟨a,.inl rfl,ha⟩
  by_cases hb : p b ≠ x ∧ p b ≠ y
  · exact ⟨b,.inr (.inl rfl),hb⟩
  exact ⟨d,.inr (.inr rfl),by grind⟩

private theorem outer_connected (c : Coordinates F 8 k p) (reg : Regular F) :
    Marked.Connected F (p 14) (p 15) := by
  have mem : p 14 ∈ F.points := c.mem (by decide)
  obtain ⟨⟨a,b,g⟩,edge,e⟩ := List.mem_map.mp mem
  change a = p 14 at e
  subst a
  have eq : Diagram.T F (p 14) = p 15 := c.top 14 (by decide)
  have same : b = p 15 := (Splice.partner_of_mem reg.top edge).symm.trans eq
  rw [←same]
  exact .edge (List.mem_append_left _ edge)

private theorem choose_outer (c : Coordinates F 8 k p) (reg : Regular F)
    (hi : k ≤ 7) (x y : Point) (sep : x = y ∨ x = p 2 ∨ ¬ Marked.Connected F x y) :
    ∃ j, 2*k ≤ j ∧ j < 16 ∧ p j ≠ x ∧ p j ≠ y := by
  by_cases small : k ≤ 6
  · obtain ⟨j,a,b,d⟩ := choose_three c reg x y 12 14 15 (by decide) (by decide) (by decide)
    exact ⟨j,by omega,by omega,b,d⟩
  have ne : p 14 ≠ p 15 := fun e =>
    (by decide : 14 ≠ 15) ((c.inj reg (by decide) (by decide)).mp e)
  have nx : p 2 ≠ p 14 := fun e =>
    (by decide : 2 ≠ 14) ((c.inj reg (by decide) (by decide)).mp e)
  have ny : p 2 ≠ p 15 := fun e =>
    (by decide : 2 ≠ 15) ((c.inj reg (by decide) (by decide)).mp e)
  have path := outer_connected c reg
  by_cases ok : p 14 ≠ x ∧ p 14 ≠ y
  · exact ⟨14,by omega,by decide,ok⟩
  have back := path.symm
  exact ⟨15,by omega,by decide,by grind⟩

private theorem spare_aux (c : Coordinates F 8 k p) (reg : Regular F)
    (lo : 2 ≤ k) (hi : k ≤ 8) (x y : Point)
    (sep : x = y ∨ x = p 2 ∨ ¬ Marked.Connected F x y) (ok : k = 2 → x ≠ p 2 ∧ y ≠ p 2) :
    ∃ e, Candidate k e ∧ p e.1 ≠ x ∧ p e.2 ≠ x ∧ p e.1 ≠ y ∧ p e.2 ≠ y := by
  by_cases one : k = 8
  · subst k
    obtain ⟨i,ai,xi,yi⟩ := choose_three c reg x y 2 4 6 (by decide) (by decide) (by decide)
    obtain ⟨j,aj,xj,yj⟩ := choose_three c reg x y 8 10 12 (by decide) (by decide) (by decide)
    refine ⟨(i,j),?_,xi,xj,yi,yj⟩
    simp only [Candidate,Admissible,Avoid,Ne,Prod.mk.injEq,ite_true]
    omega
  have left : ∃ i, 2 ≤ i ∧ i < 2*k-1 ∧ p i ≠ x ∧ p i ≠ y := by
    by_cases tiny : k = 2
    · exact ⟨2,by decide,by omega,(ok tiny).1.symm,(ok tiny).2.symm⟩
    obtain ⟨i,a,b,d⟩ := choose_three c reg x y 2 3 4 (by decide) (by decide) (by decide)
    exact ⟨i,by omega,by omega,b,d⟩
  obtain ⟨i,li,ri,xi,yi⟩ := left
  obtain ⟨j,lj,rj,xj,yj⟩ := choose_outer c reg (by omega) x y sep
  refine ⟨(i,j),?_,xi,xj,yi,yj⟩
  simp only [Candidate,Admissible,Avoid,Ne,Prod.mk.injEq,ite_eq_right one]
  omega

theorem Coordinates.spare (c : Coordinates F 8 k p) (reg : Regular F)
    (lo : 2 ≤ k) (hi : k ≤ 8) (x : Point) (ok : k = 2 → x ≠ p 2) :
    ∃ e, Candidate k e ∧ p e.1 ≠ x ∧ p e.2 ≠ x := by
  obtain ⟨e,a,b,d,_⟩ := spare_aux c reg lo hi x x (.inl rfl) (fun h => ⟨ok h,ok h⟩)
  exact ⟨e,a,b,d⟩

theorem Coordinates.spare_two (c : Coordinates F 8 k p) (reg : Regular F)
    (lo : 3 ≤ k) (hi : k ≤ 8) (x y : Point) (diff : ¬ Marked.Connected F x y) :
    ∃ e, Candidate k e ∧ p e.1 ≠ x ∧ p e.2 ≠ x ∧ p e.1 ≠ y ∧ p e.2 ≠ y :=
  spare_aux c reg (by omega) hi x y (.inr (.inr diff)) (by omega)

theorem Coordinates.spare_two_small (c : Coordinates F 8 k p) (reg : Regular F)
    (small : k = 2) (x y : Point) (hx : x ≠ p 2) (hy : y ≠ p 2) :
    ∃ e, Candidate k e ∧ p e.1 ≠ x ∧ p e.2 ≠ x ∧ p e.1 ≠ y ∧ p e.2 ≠ y := by
  subst k
  obtain ⟨j,a,b,d⟩ := choose_three c reg x y 12 14 15 (by decide) (by decide) (by decide)
  refine ⟨(2,j),?_,hx.symm,b,hy.symm,d⟩
  rcases a with rfl|rfl|rfl <;> decide


theorem Coordinates.spare_at_two (c : Coordinates F 8 k p) (reg : Regular F)
    (lo : 3 ≤ k) (hi : k ≤ 8) (y : Point) :
    ∃ e, Candidate k e ∧ p e.1 ≠ p 2 ∧ p e.2 ≠ p 2 ∧ p e.1 ≠ y ∧ p e.2 ≠ y :=
  spare_aux c reg (by omega) hi (p 2) y (.inr (.inl rfl)) (by omega)

end Qwe.Rauzy.EightPairs
