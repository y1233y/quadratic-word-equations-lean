import Qwe.SelectBasic

/-! The two negative heads force both suffixes of a witness to have
constant value −1. -/
namespace Qwe.Rauzy.Select.Values

variable {s : State} {l : List Nat} {a b : Nat → Int} {i : Nat}

theorem down (h : Values s l a b) (i : Nat) (hi : i ∈ kept s l) :
    -1 ≤ b i ∧ b i ≤ 1 := by
  have bound := h.up i hi
  by_cases neg : Neg s i
  · rw [(h.rel i hi).1 neg]; omega
  · rw [(h.rel i hi).2 neg]; exact bound

theorem x_value (h : Values s l a b) (neg : BothNegative s) : b (X s) = -1 := by
  rw [(h.rel _ List.mem_cons_self).1 neg.1,h.top]

theorem y_value (h : Values s l a b) (neg : BothNegative s) : a (Y s) = -1 := by
  have z := (h.rel (Y s) (List.mem_cons_of_mem _ List.mem_cons_self)).1 neg.2
  rw [h.bot] at z
  omega

private theorem equal_idx {u : List Nat} {j : Nat} (mem : j ∈ u) (eq : u.idxOf i = u.idxOf j) :
    i = j := by
  have hj := List.idxOf_lt_length_of_mem mem
  have hi : u.idxOf i < u.length := eq.symm ▸ hj
  have key := List.getElem_idxOf hi
  simp only [eq] at key
  exact key.symm.trans (List.getElem_idxOf hj)

theorem after_y (h : Values s l a b) (v : Proper s) (neg : BothNegative s)
    (hi : i ∈ kept s l) (out : ¬ Left s i) : a i = -1 := by
  have head := h.y_value neg
  rcases Nat.eq_or_lt_of_le (Nat.le_of_not_gt out) with eq|gt
  · rw [equal_idx (y_mem v) eq.symm]; exact head
  have bound := h.up i hi
  have dec := h.u _ (List.mem_cons_of_mem _ List.mem_cons_self) _ hi gt
  omega

theorem after_x (h : Values s l a b) (v : Proper s) (neg : BothNegative s)
    (hi : i ∈ kept s l) (out : ¬ Right s i) : b i = -1 := by
  have head := h.x_value neg
  rcases Nat.eq_or_lt_of_le (Nat.le_of_not_gt out) with eq|gt
  · rw [equal_idx (v.1.2.mem_iff.mp (x_mem v)) eq.symm]; exact head
  have bound := h.down i hi
  have dec := h.v _ List.mem_cons_self _ hi gt
  omega

end Qwe.Rauzy.Select.Values
