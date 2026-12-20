import Qwe.Duality
import Qwe.Checkpoints
import Qwe.Assembly
import Qwe.Positive

/-! The geometric assumptions are theorem arguments. In particular, none
of the declarations asserts the missing geometric statements as axioms. -/
namespace Qwe

theorem certificates_of_proposition11 {C : Nat} (p : Rauzy.Proposition11 C) :
    ∃ K, CertificateBound K 15 := certificates_of_shortening (Signed.shorten_of_proposition11 p)

namespace Rauzy

theorem positive_bound {D : Nat} (dm : DayManea D) : PositiveBound (D*2^10 + 2) :=
  fun v d i p o => onlyS_cost dm v d i p o

structure Geometry.Remaining (G : Geometry) : Prop where
  small : ∃ k, G.Small k
  entry : ∃ k, G.Entry k
  connect : ∃ k, G.Connect k
  representatives : ∃ k, G.Representatives k
  noReturn : G.NoReturn

theorem proposition11_of_geometry {G : Geometry} {D : Nat}
    (dm : DayManea D) (geo : G.Remaining) : ∃ C, Proposition11 C :=
  proposition11_from_lemmas geo.small ⟨_,positive_bound dm⟩ geo.entry
    geo.connect geo.representatives geo.noReturn

theorem certificates_of_geometry {G : Geometry} {D : Nat}
    (dm : DayManea D) (geo : G.Remaining) : ∃ K, CertificateBound K 15 := by
  obtain ⟨C,p⟩ := proposition11_of_geometry dm geo
  exact certificates_of_proposition11 p

end Rauzy
end Qwe
