import Qwe.NearNormal

/-! One marked endpoint can follow either incident edge, with
both travel directions bounded. The other endpoint is free. -/
namespace Qwe.Rauzy.Near
open Diagram Marked

def Mobile (F : Frame) : Prop :=
  ∀ {s : State} {m : Place} {u : Row}, Proper s → blank s = normal true u →
    (∀ x ∈ u, x.sign = false) → Displays F m s →
    ∀ b j : Bool, ∃ t n l, Proper t ∧ blank t = normal true l ∧ (∀ x ∈ l, x.sign = false) ∧
      Displays F n t ∧ pin n b = partner (endpoints (F.row j)) (pin m b) ∧
      Cost 24 s t ∧ Cost 24 t s

end Qwe.Rauzy.Near
