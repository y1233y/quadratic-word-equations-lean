import Qwe.ReturnReach
namespace Qwe.Rauzy.Return
open Marked

def RankClaim := ∀ (s : State), Standard s → Clean s → Separated s → mu s ≤ 5

def radius (K : Nat) := Near.radius + 3 + Induced.pathCost K

theorem exclude {K a b : Nat} (small : RankClaim) (solution : Induced.Solution K)
    (le : a ≤ b) (enough : radius K ≤ a) : (geometry a b le).ExcludeEntry := by
  intro root _ high meet
  have h : Near.radius + 3 ≤ a := by unfold radius at enough; omega
  rcases reduce h high meet with ⟨s,std,clean,large,sep⟩|⟨s,e,t,d,r,j,ex,i⟩
  · have := small _ std clean sep
    omega
  obtain ⟨z,p,f,go,back⟩ := trip solution (i.long (outside_clean h high ex))
  have bound : Induced.pathCost K * s.1.length ≤ a * s.1.length :=
    Nat.mul_le_mul_right _ (by unfold radius at enough; omega)
  exact ex.2.2.1 ⟨_,p,f,go.mono bound,back.mono bound⟩
end Qwe.Rauzy.Return
