import Qwe.NearReduced
import Qwe.RauzyBound
import Qwe.HardExample

/-! Unconditional bounds. The quadratic number of representatives in
Near.wide_proposition11 is enough here. The alternative linear estimate
and a second derivation are in Qwe.NearLinear. -/
namespace Qwe

theorem Rauzy.proposition11 : ∃ C, Rauzy.Proposition11 C :=
  Rauzy.Near.wide_proposition11

theorem signed_bound : ∃ C, BalancedBound C 13 := by
  obtain ⟨_,prop⟩ := Rauzy.proposition11
  exact ⟨_,balanced_of_one (by decide) (Signed.shorten_of_proposition11 prop)⟩

theorem system_bound : ∃ C, SystemBound C 13 := by
  obtain ⟨_,signed⟩ := signed_bound
  exact ⟨_,systems_of_balanced (by decide) boundary_reduction signed⟩

theorem accepting_path_bound : ∃ C, AcceptBound C 15 := by
  obtain ⟨_,short⟩ := system_bound
  exact ⟨_,accept_of_systems short⟩

theorem certificate_bound : ∃ C, CertificateBound C 15 := by
  obtain ⟨_,short⟩ := accepting_path_bound
  exact ⟨_,certificates_of_accept short⟩

namespace Bit
/-- Polynomial witnesses and verification for all bit strings, including
malformed inputs. The second projection uses the bit-list cost semantics. -/
theorem polynomial_verifier :
    (∀ s p, (machine s p).2 ≤ 14*(s.length+p.length+8)^3) ∧
    ∃ C, ∀ s, Language s ↔ ∃ p : Stream, p.length ≤ C*s.length^15 ∧
      (machine s p).1 = true := by
  obtain ⟨_,short⟩ := certificate_bound
  exact ⟨(verification short).1,_,(verification short).2⟩

/-- A single input-size polynomial bounds verification on the entire
certificate ball, including certificates that fail. -/
theorem polynomial_witness :
    ∃ C D : Nat, ∀ s : Stream,
      (Language s ↔ ∃ p : Stream, p.length ≤ C*s.length^15 ∧ (machine s p).1 = true) ∧
      ∀ p : Stream, p.length ≤ C*s.length^15 → (machine s p).2 ≤ D*(s.length+8)^45 := by
  obtain ⟨bound,C,iff⟩ := polynomial_verifier
  refine ⟨C,14*(1+C)^3,fun s => ⟨iff s,?_⟩⟩
  intro p len
  have h := Nat.le_self_pow (by decide : 15 ≠ 0) (s.length+8)
  have i := Nat.le_trans len (Nat.mul_le_mul_left C
    (Nat.pow_le_pow_left (Nat.le_add_right s.length 8) 15))
  have small : s.length+p.length+8 ≤ (1+C)*(s.length+8)^15 := by
    rw [Nat.add_mul,Nat.one_mul]
    omega
  apply Nat.le_trans (bound s p)
  apply Nat.le_trans (Nat.mul_le_mul_left 14 (Nat.pow_le_pow_left small 3))
  rw [Nat.mul_pow,← Nat.pow_mul,← Nat.mul_assoc]
  exact Nat.le_refl _

/-- The two computational conclusions on exactly the same input language.
The standard hardness of X3C and a machine simulation are external. -/
theorem verified_bounds :
    (∃ C, ∀ s, Language s ↔ ∃ p : Stream, p.length ≤ C*s.length^15 ∧
      (machine s p).1 = true) ∧
    (∀ s p, (machine s p).2 ≤ 14*(s.length+p.length+8)^3) ∧
    (∀ s, (Hard.transduce s).2 ≤ 320*(s.length+8)^3) ∧
    (∀ s, (Hard.reduce s).length ≤ 230*(s.length+8)^2) ∧
    (∀ s, Hard.X3C s ↔ Language (Hard.reduce s)) :=
  ⟨polynomial_verifier.2,polynomial_verifier.1,Hard.bit_reduction⟩

end Bit
end Qwe
