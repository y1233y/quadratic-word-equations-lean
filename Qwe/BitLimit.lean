import Qwe.BitVerifier

/-! Explicit cubic estimates for the bit-list verifier. -/
namespace Qwe.Bit
variable {N M u : Nat}

theorem square_mono {a b : Nat} (h : a ≤ u) (k : b ≤ u) : a*b ≤ u^2 := by
  rw [Nat.pow_two]
  exact Nat.mul_le_mul h k

theorem to_cube (p : 1 ≤ u) : u ≤ u^2 ∧ u^2 ≤ u^3 := by
  have first : u ≤ u^2 := by rw [Nat.pow_two]; exact Nat.le_mul_of_pos_left _ p
  have second : u^2 ≤ u^3 := by rw [Nat.pow_succ]; exact Nat.le_mul_of_pos_right _ p
  exact ⟨first,second⟩

theorem parse_cubic (h : N+3 ≤ u) : parseLimit N ≤ 5*u^3 := by
  have p := to_cube (u := u) (by omega)
  have a := square_mono (u := u) (a := N+2) (b := N+2) (by omega) (by omega)
  unfold parseLimit
  omega

theorem inspect_cubic (h : N+3 ≤ u) : inspectLimit N ≤ 4*u^3 := by
  have p := to_cube (u := u) (by omega)
  have a := square_mono (u := u) (a := N+1) (b := N+3) (by omega) h
  have b : (N+1)*(N+3)+3 ≤ 2*u^2 := by omega
  have c : N*((N+1)*(N+3)+3) ≤ 2*u^3 := by
    have r := Nat.mul_le_mul (show N ≤ u by omega) b
    rw [Nat.mul_left_comm u 2, Nat.mul_comm u (u^2),←Nat.pow_succ] at r
    exact r
  unfold inspectLimit
  omega

theorem cubic (N M : Nat) : timeLimit N M ≤ 14*(N+M+8)^3 := by
  let u := N+M+8
  have p := to_cube (u := u) (by unfold u; omega)
  have h : N+3 ≤ u := by unfold u; omega
  have k : M+3 ≤ u := by unfold u; omega
  have rd := parse_cubic h
  have iq := inspect_cubic h
  have sq := square_mono (u := u) (a := N) (b := N+3) (by omega) h
  have one : stepLimit N + 1 ≤ 2*u^2 := by unfold stepLimit; unfold u at *; omega
  have exe : M*(stepLimit N + 1) ≤ 2*u^3 := by
    have r := Nat.mul_le_mul (show M ≤ u by omega) one
    rw [Nat.mul_left_comm u 2, Nat.mul_comm u (u^2),← Nat.pow_succ] at r
    exact r
  change _ ≤ 14*u^3
  unfold timeLimit replayLimit
  omega

theorem verification {C : Nat} (short : CertificateBound C 15) :
    (∀ s p, (machine s p).2 ≤ 14*(s.length+p.length+8)^3) ∧
    (∀ s, Language s ↔ ∃ p : Stream, p.length ≤ 3*C*s.length^15 ∧ (machine s p).1 = true) :=
  ⟨fun s p => Nat.le_trans (machine_time s p) (cubic _ _), bounded_iff short⟩

end Qwe.Bit
