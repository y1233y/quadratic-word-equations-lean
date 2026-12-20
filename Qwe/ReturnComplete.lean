import Qwe.ReturnRank
import Qwe.InducedSolution

/-! Lemma 21 for the concrete geometry. The proof applies without
any initiality condition on the distinguished proper pair. -/
namespace Qwe.Rauzy
namespace Return
def threshold : Nat := radius 6

theorem absent {a b : Nat} (le : a ≤ b) (ha : threshold ≤ a)
    {root : State} (high : 6 ≤ Marked.mu root) :
    ¬ Encounter ((Marked.geometry a b le).Exterior root) := by
  intro meet
  unfold threshold radius at ha
  have h : Near.radius + 3 ≤ a := by omega
  rcases reduce h high meet with ⟨s,std,clean,large,sep⟩|⟨s,e,t,d,r,j,ex,i⟩
  · have := rank_claim _ std clean sep
    omega
  obtain ⟨z,p,f,go,back⟩ := trip Induced.solution (i.long (outside_clean h high ex))
  have bound : Induced.pathCost 6 * s.1.length ≤ a * s.1.length :=
    Nat.mul_le_mul_right _ (by omega)
  exact ex.2.2.1 ⟨_,p,f,go.mono bound,back.mono bound⟩
end Return

namespace Marked
variable {a b : Nat}

theorem exclude_entry (le : a ≤ b) (ha : Return.threshold ≤ a) : (geometry a b le).ExcludeEntry :=
  fun _ hi => Return.absent le ha hi

theorem lemma21 (le : a ≤ b) (ha : Return.threshold ≤ a) : (geometry a b le).NoReturn :=
  Geometry.noReturn (exclude_entry le ha)
end Marked
end Qwe.Rauzy
