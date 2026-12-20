import Qwe.PotentialDefs

/-!
# Counting common prefixes in §5.4

Keeping any subset of the internal names cannot increase the potential.
Every old common prefix yields a new one at the filtered prefix length.
That length increases by at most one each time, so no new missing index
can be skipped when accounting for the old missing indices.
-/
namespace Qwe.Signed

variable {u v u' v' : List Nat} {k : Nat}

theorem Common.symm (h : Common u v k) : Common v u k :=
  List.Perm.symm h

theorem Common.filter (h : Common u v k) (p : Nat → Bool) :
    Common (u.filter p) (v.filter p) ((u.take k).filter p).length := by
  have raw (l : List Nat) :
      (l.filter p).take ((l.take k).filter p).length = (l.take k).filter p := by
    have eq : l.filter p = (l.take k).filter p ++ (l.drop k).filter p := by
      rw [← List.filter_append, List.take_append_drop]
    rw [eq,List.take_left]
  have hp := List.Perm.filter p h
  rw [Common,raw u,hp.length_eq,raw v]
  exact hp

private def upto (u v : List Nat) (n : Nat) :=
  (List.range' 1 n).countP (missing u v)

private theorem succ (u v : List Nat) (n : Nat) :
    upto u v (n+1) = upto u v n + if (u.take (n+1)).Perm (v.take (n+1)) then 0 else 1 := by
  rw [upto, List.range'_1_concat, List.countP_append, Nat.add_comm 1 n]
  by_cases h : (u.take (n+1)).Perm (v.take (n+1)) <;> simp [upto,missing,h]

private theorem filter_aux (p : Nat → Bool) (u v : List Nat) (n : Nat) :
    upto (u.filter p) (v.filter p) ((u.take n).filter p).length ≤ upto u v n := by
  induction n with
  | zero => simp [upto]
  | succ n ih =>
    have e : ((u.take (n+1)).filter p).length = ((u.take n).filter p).length ∨
        ((u.take (n+1)).filter p).length = ((u.take n).filter p).length + 1 := by
      rw [List.take_add_one,List.filter_append,List.length_append]
      cases u[n]? with
      | none => simp
      | some a => cases h : p a <;> simp [h]
    rw [succ u v]
    rcases e with eq | eq
    · rw [eq]
      omega
    · rw [eq,succ]
      by_cases h : Common u v (n+1)
      · have k := h.filter p
        rw [eq] at k
        unfold Common at h k
        rw [ite_eq_left h,ite_eq_left k]
        exact ih
      · unfold Common at h
        rw [ite_eq_right h]
        split <;> omega

theorem prefixPotential_filter (p : Nat → Bool) (u v : List Nat) :
    prefixPotential (u.filter p) (v.filter p) ≤ prefixPotential u v := by
  have h := filter_aux p u v u.length
  rw [List.take_length] at h
  exact h

private theorem mono_aux (keep : ∀ k, Common u v k → Common u' v' k) (n : Nat) :
    upto u' v' n ≤ upto u v n := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    rw [succ,succ]
    by_cases h : Common u v (n+1)
    · have m := keep _ h
      unfold Common at h m
      rw [ite_eq_left h,ite_eq_left m]
      exact ih
    · unfold Common at h
      rw [ite_eq_right h]
      split <;> omega

theorem prefixPotential_mono (len : u.length = u'.length)
    (keep : ∀ k, Common u v k → Common u' v' k) :
    prefixPotential u' v' ≤ prefixPotential u v := by
  unfold prefixPotential
  rw [← len]
  exact mono_aux keep u.length

/-- A newly common prefix reduces the potential strictly if the length
    stays fixed and no old common prefix is lost. -/
theorem prefixPotential_strict (len : u.length = u'.length)
    (keep : ∀ j, Common u v j → Common u' v' j)
    (bound : k ≤ u.length) (lost : ¬Common u v k) (gain : Common u' v' k) :
    prefixPotential u' v' < prefixPotential u v := by
  suffices ∀ n, k ≤ n → upto u' v' n < upto u v n by
    unfold prefixPotential
    rw [← len]
    exact this _ bound
  intro n le
  induction n with
  | zero =>
    have : k = 0 := by omega
    subst k
    exact False.elim (lost List.Perm.rfl)
  | succ n ih =>
    rw [succ,succ]
    by_cases eq : k = n+1
    · subst k
      unfold Common at lost gain
      rw [ite_eq_right lost,ite_eq_left gain]
      have := mono_aux keep n
      omega
    · have := ih (by omega)
      by_cases h : Common u v (n+1)
      · have m := keep _ h
        unfold Common at h m
        rw [ite_eq_left h,ite_eq_left m]
        exact this
      · unfold Common at h
        rw [ite_eq_right h]
        split <;> omega

theorem prefixPotential_swap (len : u.length = v.length) :
    prefixPotential v u = prefixPotential u v :=
  Nat.le_antisymm (prefixPotential_mono len (fun _ h => h.symm))
    (prefixPotential_mono len.symm (fun _ h => h.symm))

theorem prefixPotential_le (u v : List Nat) : prefixPotential u v ≤ u.length := by
  unfold prefixPotential
  exact Nat.le_trans List.countP_le_length (by simp)

end Qwe.Signed
