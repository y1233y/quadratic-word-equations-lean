import Qwe.Polynomial
import Qwe.DualFinite
import Qwe.EndpointBound

/-! Main mathematical statements with the exponents of the paper.
No hypotheses about shortening, parity, or positive paths remain.
For the bit-string results see Qwe.Bit.verified_bounds. -/
namespace Qwe

/-- Theorem 1, with the finite alphabet supplied and no increase of the
common length on restriction to that alphabet. -/
theorem theorem1 :
    ∃ C, ∀ (A : List Nat) (s : System), (∀ e ∈ s, AlphabetOn A e) → sysQuad s →
      (∃ h, sysSolves h s ∧ ∀ x c, c ∈ h x → c ∈ A) →
        ∃ h, sysSolves h s ∧ (∀ x c, c ∈ h x → c ∈ A) ∧
          common h s ≤ 2 ^ (C * sysSize s ^ 13) := by
  obtain ⟨C,b⟩ := system_bound
  refine ⟨C,?_⟩
  rintro A s alph quad ⟨f,sol,_⟩
  obtain ⟨h,a,l⟩ := b _ quad ⟨f,sol⟩
  obtain ⟨q,k⟩ := common_restrict A s h alph a
  exact ⟨_,q,fun _ _ hit => of_decide_eq_true (List.mem_filter.mp hit).2,Nat.le_trans k l⟩

theorem segment_path_bound : ∃ C, SegmentBound C 15 := by
  obtain ⟨_,short⟩ := system_bound
  exact ⟨_,Endpoint.lemma8 short⟩

theorem diameter_bound : ∃ C, DiameterBound C 16 := by
  obtain ⟨_,short⟩ := segment_path_bound
  exact ⟨_,main_diameter_reduction short⟩

/-- Theorem 2. The second assertion includes unsatisfiable equations. -/
theorem theorem2 : (∃ C, AcceptBound C 15) ∧ (∃ D, DiameterBound D 16) :=
  ⟨accepting_path_bound,diameter_bound⟩

end Qwe
