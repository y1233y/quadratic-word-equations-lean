import Qwe.Basic

/-! Occurrence counts and size invariants for the five transitions of §2. -/
namespace Qwe

def occ (x : Nat) : Word → Nat
  | [] => 0
  | a :: u => (if a = .var x then 1 else 0) + occ x u

def Quadratic (e : Eqn) : Prop := ∀ i, occ i e.1 + occ i e.2 ≤ 2

@[simp] theorem occ_append (i : Nat) (a b : Word) :
    occ i (a ++ b) = occ i a + occ i b := by
  induction a with
  | nil => simp [occ]
  | cons x xs ih => simp [occ, ih, Nat.add_assoc]

theorem erase_occ (i x : Nat) (u : Word) :
    occ i (erase x u) = if i = x then 0 else occ i u := by
  induction u with
  | nil => simp [occ, erase, subst]
  | cons a u ih =>
    by_cases ha : a = .var x
    · subst a
      by_cases hi : i = x
      · subst i; simpa [erase, subst] using ih
      · simpa [erase, subst, occ, hi, Ne.symm hi] using ih
    · change occ i ((if a = .var x then [] else [a]) ++ erase x u) = _
      rw [ite_eq_right ha, List.singleton_append, occ, occ, ih]
      by_cases hi : i = x
      · subst i; simp [ha]
      · simp [hi]

theorem erase_len (x : Nat) (u : Word) :
    (erase x u).length + occ x u = u.length := by
  induction u with
  | nil => rfl
  | cons a u ih =>
    change ((if a = .var x then [] else [a]) ++ erase x u).length + occ x (a :: u) = _
    by_cases h : a = .var x <;> simp [h, occ] <;> omega

theorem ext_len (x : Nat) (y : Sym) (u : Word) :
    (ext x y u).length = u.length + occ x u := by
  induction u with
  | nil => rfl
  | cons a u ih =>
    change ((if a = .var x then [y, .var x] else [a]) ++ ext x y u).length = _
    by_cases h : a = .var x <;> simp [h, occ] <;> omega

theorem ext_occ (i x : Nat) (y : Sym) (u : Word) :
    occ i (ext x y u) = occ i u + (if y = .var i then occ x u else 0) := by
  induction u with
  | nil => simp [occ, ext, subst]
  | cons a u ih =>
    change occ i ((if a = .var x then [y, .var x] else [a]) ++ ext x y u) = _
    by_cases ha : a = .var x
    · subst a
      simp [occ, ih]; split <;> omega
    · simp [occ, ih, ha]; split <;> omega

theorem Step.flip {e f : Eqn} (h : Step e f) : Step e.swap f.swap := by
  cases h with
  | eraseL => exact .eraseR
  | eraseR => exact .eraseL
  | cancel => exact .cancel
  | extendL h => exact .extendR h
  | extendR h => exact .extendL h

theorem Step.control {e f : Eqn} (h : Step e f) (q : Quadratic e) :
    size f ≤ size e ∧ ∀ i, occ i f.1 + occ i f.2 ≤ occ i e.1 + occ i e.2 := by
  cases h with
  | @eraseL x u v =>
    constructor
    · have a := erase_len x u
      have b := erase_len x v
      simp only [size, List.length_cons]
      omega
    · intro i
      simp only [erase_occ, occ]
      split <;> omega
  | @eraseR x u v =>
    constructor
    · have a := erase_len x u
      have b := erase_len x v
      simp only [size, List.length_cons]
      omega
    · intro i
      simp only [erase_occ, occ]
      split <;> omega
  | cancel =>
    constructor
    · simp [size]; omega
    · intro i; simp only [occ]; omega
  | @extendL x y u v hn =>
    have hx := q x
    simp [occ, hn] at hx
    constructor
    · simp only [size, List.length_cons, ext_len]; omega
    · intro i
      simp only [occ, ext_occ]
      by_cases h : y = .var i <;> simp only [h, ite_true, ite_false] <;> omega
  | @extendR x y u v hn =>
    have hx := q x
    simp [occ, hn] at hx
    constructor
    · simp only [size, List.length_cons, ext_len]; omega
    · intro i
      simp only [occ, ext_occ]
      by_cases h : y = .var i <;> simp only [h, ite_true, ite_false] <;> omega

theorem Step.quadratic {e f : Eqn} (h : Step e f) (q : Quadratic e) : Quadratic f :=
  fun i => Nat.le_trans ((h.control q).2 i) (q i)

theorem Step.size_le {e f : Eqn} (h : Step e f) (q : Quadratic e) : size f ≤ size e :=
  (h.control q).1

theorem Steps.control {e f : Eqn} (p : Steps e f) (q : Quadratic e) :
    Quadratic f ∧ size f ≤ size e := by
  induction p with
  | refl => exact ⟨q, Nat.le_refl _⟩
  | cons step _ ih =>
    obtain ⟨q', h⟩ := ih (step.quadratic q)
    exact ⟨q', Nat.le_trans h (step.size_le q)⟩

end Qwe
