import Qwe.NearCount

namespace Qwe.Rauzy.Near
open Diagram Marked Chains.Distribution Select Promote

/-- A fixed list of markers for the component. A cleared state
contracts onto a subpair that retains both heads and a witness to P.
Only a single run of bottom wins is needed in either direction. -/
structure Basis (root : State) where
  M : Kit
  L : List Nat
  nd : L.Nodup
  le : L.length ≤ root.1.length
  regular : Regular (Cuts.core (frame root))
  get : ∀ {s i j}, Region root s → Context s i j →
    ∃ t i' j' A, Proper t ∧ Clear t ∧ Shape t i' j' ∧ Reduced t ∧
      Emb t s id ∧ (∃ m, Displays (Cuts.core (frame root)) m t) ∧
      Fits t L A ∧ Cost 1 s (Cuts.expand M t A) ∧ Cost 1 (Cuts.expand M t A) s

end Qwe.Rauzy.Near
