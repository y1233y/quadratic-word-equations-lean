import Qwe.PositiveWalk
import Qwe.Positive
import Qwe.AssemblyClaims

/-! Appendix B, Lemma 41. A path on a proper all-positive pair can
be replaced without changing any directed gap at either endpoint. -/
namespace Qwe.Rauzy.Appendix

def LinearWalk (C : Nat) : Prop :=
  ∀ {k : Nat} {u v w z : Plain.Row}, Plain.Basic u v → NoSplit u v →
    2 ≤ u.length → Plain.Walk k u v w z → Plain.Walk (C * u.length) u v w z

def LinearRuns (C : Nat) : Prop :=
  ∀ {s t : State} {as : List Act}, Proper s → AllPos s → Path s as t →
    ∃ bs, Path s bs t ∧ OnlyS bs ∧ runs bs ≤ C * s.1.length

end Qwe.Rauzy.Appendix
