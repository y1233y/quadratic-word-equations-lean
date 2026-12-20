import Qwe.PaperBounds
import Qwe.PositiveComplete

/-! Independent discharge of the external premise. Only the
permutation case of Theorem 8.11 is needed for PaperBounds. -/
namespace Qwe.Rauzy.Paper

theorem to_diameter {C : Nat} (dm : DayManea C) : Diameter811 C := by
  rintro _ f ⟨u,v,rfl,nd,perm,basic⟩ _ len ⟨k,path⟩
  simp only [Qwe.size,plainEq,List.length_map,←perm.length_eq] at len
  refine dm u v (by omega) nd perm ?_ f k path
  intro a b c d l r p an
  have ln := perm.length_eq
  rw [l,r,List.length_append,List.length_append,p.length_eq] at ln
  by_cases cn : c = []
  · exact cn
  have bn : b ≠ [] := fun h => an (List.eq_nil_of_length_eq_zero (by rw [p.length_eq,h]; rfl))
  have dn : d ≠ [] := by
    rintro rfl
    exact cn (List.eq_nil_of_length_eq_zero (by simpa using ln))
  exact False.elim (basic _ _ _ _ l r an bn cn dn (fun _ => p.mem_iff))

theorem independent : Diameter811 1 := to_diameter Plain.dayManea

end Qwe.Rauzy.Paper
namespace Qwe.Paper

/-- Discharge the diameter premise. The known lower bound remains
explicit, exactly as in the proof of Corollary 3. -/
theorem verified : Corollary3 := corollary3 Rauzy.Paper.independent

end Qwe.Paper
