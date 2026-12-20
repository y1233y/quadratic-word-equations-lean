import Qwe.PotentialDefs

/-! Internal orders and per-row multiplicities in §5.4. -/
namespace Qwe.Signed

variable {e f : Row × Row} {s : Sys}

@[simp] theorem internal_swap (e : Row × Row) : internal e.swap = internal e := by
  funext x
  simp [internal, and_comm]

@[simp] theorem order_swap (e : Row × Row) (u : Row) : order e.swap u = order e u := by
  rw [order, internal_swap]
  rfl

@[simp] theorem order_append (e : Row × Row) (u v : Row) :
    order e (u ++ v) = order e u ++ order e v := List.filterMap_append

theorem count_order (x : Nat) (e : Row × Row) (u : Row) :
    (order e u).count x = if internal e x then count x u else 0 := by
  induction u with
  | nil => simp [order]
  | cons a u ih =>
    rw [count_cons]
    cases a with
    | mk a b =>
      cases a with
      | con c => simpa [order,selected,bit,List.filterMap_cons] using ih
      | var y =>
        unfold order at ih ⊢
        by_cases eq : y = x
        · subst y
          cases h : internal e x <;> simp [selected,h,bit,ih,Nat.add_comm]
        · cases h : internal e y <;> simp [selected,h,bit,eq,ih]

theorem mem_order {x : Nat} {e : Row × Row} {u : Row} :
    x ∈ order e u ↔ internal e x = true ∧ 0 < count x u := by
  rw [← List.count_pos_iff, count_order]
  cases h : internal e x <;> simp

theorem Balanced.order_perm (bal : Balanced (e::s)) :
    (order e e.1).Perm (order e e.2) := by
  apply List.perm_iff_count.mpr
  intro x
  rw [count_order,count_order]
  split
  next h =>
    have := bal.bounds x
    rw [L_cons,R_cons] at this
    simp only [internal,decide_eq_true_eq] at h
    omega
  next => rfl

private theorem nodup_count (u : List Nat) (c : ∀ x, u.count x ≤ 1) : u.Nodup := by
  induction u with
  | nil => exact .nil
  | cons a u ih =>
    rw [List.nodup_cons]
    constructor
    · intro h
      have := List.count_pos_iff.mpr h
      have b := c a
      simp at b
      omega
    · apply ih
      intro x
      have h := c x
      rw [List.count_cons] at h
      omega

theorem Balanced.order_nodup (bal : Balanced (e::s)) : (order e e.1).Nodup := by
  apply nodup_count
  intro x
  have h := (bal.bounds x).2
  rw [L_cons] at h
  rw [count_order]
  split <;> omega

theorem Transfer.count_eq (m : Transfer e f) (x : Nat) :
    count x f.1 = count x e.1 ∧ count x f.2 = count x e.2 := by
  induction m with
  | positive | negative => simp [bit] <;> omega
  | flip _ ih => exact ih.symm

theorem Transfer.internal_eq (m : Transfer e f) : internal f = internal e := by
  funext x
  rw [internal,internal,(m.count_eq x).1,(m.count_eq x).2]

end Qwe.Signed
