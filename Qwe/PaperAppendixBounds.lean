import Qwe.PaperAppendixConclusions
import Qwe.PaperAppendixReplay
import Qwe.PaperBounds
import Qwe.PaperLinear

/-!
Appendix B, Theorem 40 from Lemma 41, and both statements under the
remaining two-representative hypothesis on large contracted pairs.
-/
namespace Qwe.Paper.Appendix
open Rauzy Marked Rauzy.Appendix
variable {D : Nat}

/-- §6.5 uses the same geometric inputs as the main proof. -/
theorem proposition11 (linear : LinearWalk D) : ∃ C, Cubic C :=
  cubic_of_claims linear (le := paperOrder)
    ⟨⟨_,paper_entry paperOrder⟩, ⟨_,same_parity paperOrder⟩,
      ⟨_,paper_lemma20 paperOrder inner_large (Nat.le_refl _)⟩,
      paper_exclude_entry paperOrder (Nat.le_refl _)⟩

theorem system_bound (linear : LinearWalk D) : ∃ C, SystemBound C 4 := by
  obtain ⟨_,short⟩ := proposition11 linear
  exact ⟨_,systems_of_balanced (by decide) boundary_reduction (Signed.sharp_balanced short)⟩

theorem theorem40 (linear : LinearWalk D) : Theorem40 := by
  obtain ⟨_,b⟩ := system_bound linear
  exact theorem40_from_system b

theorem theorem40_of_lemma41 (h : LinearRuns D) : Theorem40 :=
  theorem40 (walk_of_lemma41 h)

theorem linear_of_two (two : Plain.TwoRepresentatives D) : LinearWalk (4*D + 999999999) :=
  fun h ns len p => Plain.linear_positive two h ns len p

theorem lemma41_of_two (two : Plain.TwoRepresentatives D) : LinearRuns (4*D + 999999999) :=
  lemma41 (linear_of_two two)

theorem theorem40_of_two (two : Plain.TwoRepresentatives D) : Theorem40 :=
  theorem40 (linear_of_two two)

end Qwe.Paper.Appendix
