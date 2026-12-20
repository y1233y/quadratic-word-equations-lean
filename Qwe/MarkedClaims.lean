import Qwe.Contract
import Qwe.SelfProject
import Qwe.FirstEntry

/-! Specialization to the marked projections. Lemma 17(1) is
proved in Contract. Of the four large-rank claims below, entry is discharged in Promote. -/
namespace Qwe.Rauzy.Marked
variable {a b : Nat}

structure Claims (le : a ≤ b) : Prop where
  entry : ∃ K, (geometry a b le).Entry K
  connect : ∃ K, (geometry a b le).SameParity K
  representatives : ∃ K, (geometry a b le).Representatives K
  first : (geometry a b le).ExcludeEntry

theorem Claims.obligations {le : a ≤ b} (h : Claims le) : (geometry a b le).Obligations := by
  exact ⟨⟨Cuts.bound,fun v d i p _ small _ => small_rank v d i p small⟩,
    h.entry,h.connect,h.representatives,Geometry.noReturn h.first⟩

theorem main {D : Nat} {le : a ≤ b} (dm : DayManea D) (claims : Claims le) :
    (∃ C, Proposition11 C) ∧ (∃ L, CertificateBound L 15) := by
  obtain ⟨p,_,c⟩ := reduction dm claims.obligations
  exact ⟨p,c⟩

end Qwe.Rauzy.Marked
