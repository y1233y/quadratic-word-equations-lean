import Qwe.Bridge

/-! §5.4, the sum over the successively selected equations.
For a common multiple D of 1 through M we represent the finite series
∑ (1/i)^p exactly by multiplying it by D^p. In particular the division
in every summand used to bound the schedule is exact. -/
namespace Qwe.Signed.Series
variable {M K p q n D : Nat}

def series (D p q : Nat) : Nat :=
  ((List.range' 1 q).map (fun i => (D/i)^p)).sum

def Multiple (D M : Nat) := ∀ i, 1 ≤ i → i ≤ M → i ∣ D

private theorem multiple (M : Nat) : ∃ D, 0 < D ∧ Multiple D M := by
  induction M with
  | zero => exact ⟨1,by decide,fun _ _ _ => by omega⟩
  | succ M ih =>
    obtain ⟨D,pos,h⟩ := ih
    refine ⟨D*(M+1),Nat.mul_pos pos (by omega),?_⟩
    intro i hi le
    by_cases e : i = M+1
    · subst i; exact Nat.dvd_mul_left _ _
    · exact Nat.dvd_trans (h i hi (by omega)) (Nat.dvd_mul_right _ _)

private theorem next_term (D p q : Nat) :
    series D p (q+1) = series D p q + (D/(q+1))^p := by
  simp [series,List.range'_1_concat,Nat.add_comm 1 q]

/-- The schedule with q equations costs at most K ∑ (M/i)^p,
with both sides multiplied by D^p. -/
theorem sum_cost (s : Schedule M K p q n) (d : Multiple D M) :
    n * D^p ≤ K * M^p * series D p q := by
  induction s with
  | done => simp
  | @select q n c t small cost rest ih =>
    have cap : q+1 ≤ M := by rw [Nat.succ_mul] at small; omega
    have eq := Nat.mul_div_cancel' (d (q+1) (by omega) cap)
    have one : (t+1) * D ≤ M * (D/(q+1)) := by
      have g := Nat.mul_le_mul_right (D/(q+1)) small
      rwa [Nat.mul_assoc,eq] at g
    have step : c * D^p ≤ K * M^p * (D/(q+1))^p := by
      apply Nat.le_trans (Nat.mul_le_mul_right _ cost)
      rw [Nat.mul_assoc,Nat.mul_assoc,← Nat.mul_pow,← Nat.mul_pow]
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left one p)
    rw [Nat.add_mul,next_term,Nat.mul_add,Nat.add_comm]
    exact Nat.add_le_add ih step

/-- Uniform bound ∑ (1/i)^p ≤ 2. For i > 1 compare the i-th
term with 1/(i-1) - 1/i and retain the last reciprocal. -/
private theorem compare (D q : Nat) (hp : 2 ≤ p) :
    series D p q + D^p / q ≤ 2 * D^p := by
  induction q with
  | zero => simp [series]
  | succ q ih =>
    rw [next_term]
    by_cases zero : q = 0
    · simp [zero,series]; omega
    have step : (D/(q+1))^p * ((q+1)*(q+1)) ≤ D^p := by
      rw [← Nat.pow_two]
      apply Nat.le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) hp))
      rw [← Nat.mul_pow]
      exact Nat.pow_le_pow_left (Nat.div_mul_le_self _ _) p
    have first : (D/(q+1))^p * (q+1) ≤ D^p / (q+1) := by
      rwa [Nat.le_div_iff_mul_le (by omega),Nat.mul_assoc]
    have second := Nat.div_mul_le_self (D^p) (q+1)
    have gap : (D/(q+1))^p + D^p/(q+1) ≤ D^p/q := by
      rw [Nat.le_div_iff_mul_le (by omega),Nat.add_mul]
      rw [Nat.mul_succ] at first second
      omega
    omega

theorem bounded (D q : Nat) (hp : 2 ≤ p) : series D p q ≤ 2 * D^p :=
  Nat.le_trans (Nat.le_add_right _ _) (compare D q hp)

private theorem extend (D p : Nat) (cap : q ≤ M) : series D p q ≤ series D p M := by
  induction M with
  | zero => rw [show q = 0 by omega]; exact Nat.le_refl _
  | succ M ih =>
    by_cases eq : q = M+1
    · rw [eq]; exact Nat.le_refl _
    · rw [next_term]
      exact Nat.le_trans (ih (by omega)) (Nat.le_add_right _ _)

theorem schedule_bound (s : Schedule M K p q n) (hp : 2 ≤ p) :
    n ≤ 2 * K * M^p := by
  obtain ⟨D,pos,d⟩ := multiple M
  have size : q ≤ M := by
    cases s with
    | done => omega
    | select small _ _ => rw [Nat.succ_mul] at small; omega
  apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos (n := p) pos)
  calc
    _ ≤ K * M^p * series D p q := sum_cost s d
    _ ≤ K * M^p * series D p M := Nat.mul_le_mul_left _ (extend _ _ size)
    _ ≤ K * M^p * (2 * D^p) := Nat.mul_le_mul_left _ (bounded _ _ hp)
    _ = _ := by ac_rfl

end Qwe.Signed.Series
