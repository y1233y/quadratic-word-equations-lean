import Qwe.WidePool
import Qwe.SevenComplete
import Qwe.Promote
import Qwe.ReturnEndpoint
import Qwe.PositiveNine

/-! The strengthened positive estimate and the flexible count of
representatives give the original exponent in Proposition 11. -/
namespace Qwe.Rauzy.Marked
open Near

theorem connect {a b : Nat} (le : a ≤ b) :
    (geometry a b le).Connect Seven.runConstant := by
  intro root s t good high ps pt fromRoot link ms mt
  have nd := fromRoot.unique index_stable index_stable good.unique
  obtain ⟨F,reg,len,component⟩ := component_frame good.1.1 good.1.2.1
  obtain ⟨m,ms'⟩ := component s fromRoot
  obtain ⟨n,mt'⟩ := component t (fromRoot.trans link)
  exact same_parity le good high ps pt fromRoot link ms mt nd
    (link.unique index_stable index_stable nd)
    (link.tags_perm index_stable index_stable) (link.parity index_stable index_stable nd)
    ⟨F,m,n,reg,len,ms',mt'⟩

def innerRadius := Return.threshold
def outerRadius := fiveCost + 12 + prepCost innerRadius
theorem radius_order : innerRadius ≤ outerRadius := by
  unfold outerRadius prepCost; omega

theorem wide_bound {W : Nat → Row} {k : Nat}
    (bases : ∀ {root}, Start root → 6 ≤ mu root → Nonempty (Basis root))
    (reduce : CollectReduced W k) : ∃ C, Proposition11 C := by
  apply Wide.proposition11_from_lemmas (G := geometry innerRadius outerRadius radius_order)
  · exact ⟨Cuts.bound,fun v d i p _ small => small_rank v d i p small⟩
  · exact nine
  · exact ⟨20,entry radius_order⟩
  · exact ⟨_,connect radius_order⟩
  · exact ⟨_,quadratic_pool (Nat.le_refl _) bases reduce⟩
  · exact lemma21 radius_order (Nat.le_refl _)

end Qwe.Rauzy.Marked
