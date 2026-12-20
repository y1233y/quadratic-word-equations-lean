import Qwe.PaperExchangeRoutes

/-! Finite check 23(4) in the interface of the unbounded proof.
The projected route retains a checked common lift on each edge.
Forgetting its two parity indices gives exactly the chain needed
by EightPairs.Chain.travel. -/
namespace Qwe.PaperExchange.Link
open Qwe.Rauzy.EightPairs
variable {k : Nat} {e f : Pair}

theorem tables (lo : 2 ≤ k) (hi : k ≤ 8) :
    ∃ (g : Overlap.Table) (R : Routes), g.k = k ∧ g.Certified ∧ inspect g R = true := by
  have cases : k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 := by omega
  rcases cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨eight2,routes2,rfl,eight2_check,verified2⟩
  · exact ⟨eight3,routes3,rfl,eight3_check,verified3⟩
  · exact ⟨eight4,routes4,rfl,eight4_check,verified4⟩
  · exact ⟨eight5,routes5,rfl,eight5_check,verified5⟩
  · exact ⟨eight6,routes6,rfl,eight6_check,verified6⟩
  · exact ⟨eight7,routes7,rfl,eight7_check,verified7⟩
  · exact ⟨eight8,routes8,rfl,eight8_check,verified8⟩

theorem connected_all (lo : 2 ≤ k) (hi : k ≤ 8) (a : Admissible k e) (b : Admissible k f) :
    ∃ n, n ≤ 6 ∧ Qwe.Rauzy.EightPairs.Chain k (Admissible k) e f n := by
  obtain ⟨g,R,rfl,cert,pass⟩ := tables lo hi
  obtain ⟨n,le,p⟩ := from_overlap_table cert pass a b
  exact ⟨n,le,p.convert⟩

end Qwe.PaperExchange.Link
