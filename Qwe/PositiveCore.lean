import Qwe.PositiveContraction

/-! Reduction to clean standard forms for the Day–Manea hypothesis as
it occurs in this project. All endpoint names are kept literally. -/
namespace Qwe.Rauzy.Plain
variable {x y k C : Nat} {u v w z a b c d r s t : Row}

private theorem expand (x y : Nat) (u : Row) :
    ext x (.var y) (u.map Sym.var) = (attach y x u).map Sym.var := by
  induction u with
  | nil => rfl
  | cons i t ih =>
    by_cases eq : i = x
    · subst i; simp [ext,subst,attach,put] at ih ⊢; exact ih
    · simp [ext,subst,attach,put,eq] at ih ⊢; exact ih

private theorem rename_step {f : Eqn} (e : Step (plainEq u v) f)
    (same : Qwe.size (plainEq u v) = Qwe.size f) (h : Basic u v) :
    ∃ w z, f = plainEq w z := by
  cases u with
  | nil => have := h.perm.nil_eq; subst v; cases e
  | cons x u =>
    cases v with
    | nil => cases h.perm.eq_nil
    | cons y v =>
      simp only [plainEq,List.map_cons] at e same
      cases e with
      | eraseL =>
        have a := erase_len x (u.map Sym.var)
        have c := erase_len x (Sym.var y :: v.map Sym.var)
        simp only [Qwe.size,List.length_cons] at same a c
        omega
      | eraseR =>
        have a := erase_len y (Sym.var x :: u.map Sym.var)
        have c := erase_len y (v.map Sym.var)
        simp only [Qwe.size,List.length_cons] at same a c
        omega
      | cancel => simp [Qwe.size] at same; omega
      | extendL =>
        rw [expand,expand]
        exact ⟨x::attach y x u,attach y x v,rfl⟩
      | extendR =>
        rw [expand,expand]
        exact ⟨attach x y u,y::attach x y v,rfl⟩

theorem walk_of_equal {f : Eqn} (h : Basic u v) (path : EqualSteps k (plainEq u v) f) :
    ∃ w z, f = plainEq w z ∧ Walk k u v w z := by
  induction k generalizing u v with
  | zero => cases path; exact ⟨_,_,rfl,.stay⟩
  | succ k ih =>
    cases path with
    | cons e eq rest =>
      obtain ⟨r,s,rfl⟩ := rename_step e eq h
      have one := (backward (k := 1) (.cons e eq (.nil _)) h.nodup h.perm).walk
      obtain ⟨w,z,hd,p⟩ := ih (one.basic h) rest
      exact ⟨w,z,hd,(one.join p).mono (by omega)⟩

theorem dayManea_of_core (bound : CoreBound C) : DayManea (C + 14) := by
  intro u v size nd perm ns f k path
  have h : Basic u v := ⟨nd,perm⟩
  obtain ⟨w,z,rfl,p⟩ := walk_of_equal h path
  obtain ⟨j,le,d⟩ := (shorten_from_core bound h ns size p).slides h
  refine ⟨j,Nat.le_trans le ?_,d.forward nd perm⟩
  have ge : u.length ≤ Qwe.size (plainEq u v) := by simp [plainEq,Qwe.size]
  have small : u.length ≤ u.length^9 := by
    simpa using Nat.pow_le_pow_right (show 0 < u.length by omega) (show 1 ≤ 9 by decide)
  refine Nat.le_trans (Nat.mul_le_mul_right _ (Nat.add_le_add (Nat.le_refl _)
    (Nat.mul_le_mul_left 14 small))) ?_
  rw [←Nat.add_mul,Nat.mul_assoc,←Nat.pow_succ]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ge _)

end Qwe.Rauzy.Plain
