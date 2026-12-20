import Qwe.FiniteSelect
import Qwe.MarkedClaims

/-! Separate the combinatorial selection in §10 from the passage
from a visible four-name pattern to a seven-marked state. The
intervening directed path is supplied by the verified finite test. -/
namespace Qwe.Rauzy.Marked

variable {a b K : Nat} {le : a ≤ b}

/-- Projection selection in the large-rank case. Proved in SelectEntry. -/
def Selection : Prop :=
  ∀ {root s}, Start root → 6 ≤ mu root → Region root s →
    BothNegative s → ¬conditionA s → Finite.Filtered s

/-- Passage to seven names in §10.3. Proved in Promote. -/
def Promotion (K : Nat) : Prop :=
  ∀ {root s}, Start root → 6 ≤ mu root → Region root s → VisibleP s → four s →
    ∃ q, Proper q ∧ seven q ∧ Cost (K * s.1.length) s q

theorem entry_from_finite (le : a ≤ b) (select : Selection) (promote : Promotion K) :
    (geometry a b le).Entry (14 + K) := by
  intro root s start high reg neg fail
  obtain ⟨bs,w,path,price,_,proper,vis,mark⟩ :=
    Finite.to_four reg.1 neg ((Finite.filtered_iff reg.1.1 reg.1.2.1).mp
      (select start high reg neg fail))
  have link := Linked.edge reg.1 proper (Cost.of_path path)
  have rw : Region root w := ⟨proper,path.length.symm.trans reg.2.1,reg.2.2.trans link⟩
  obtain ⟨q,vq,seven,go⟩ := promote start high rw vis mark
  rw [←path.length] at go
  have pos := Finite.lower reg.1.1 reg.1.2.1
  refine ⟨q,vq,seven,?_⟩
  rw [Nat.add_mul]
  exact (((Cost.of_path path).mono (Nat.le_trans price
    (Nat.le_mul_of_pos_right 14 (by omega : 0 < s.1.length)))).trans go)

/-- Explicit remaining assumptions when using Appendix A.3. -/
theorem main_from_finite {D : Nat} (dm : DayManea D) (select : Selection)
    (promote : ∃ K, Promotion K) (connect : ∃ K, (geometry a b le).SameParity K)
    (reps : ∃ K, (geometry a b le).Representatives K)
    (first : (geometry a b le).ExcludeEntry) :
    (∃ C, Proposition11 C) ∧ (∃ L, CertificateBound L 15) := by
  obtain ⟨_,pr⟩ := promote
  exact main dm (le := le) ⟨⟨_,entry_from_finite le select pr⟩,connect,reps,first⟩

end Qwe.Rauzy.Marked
