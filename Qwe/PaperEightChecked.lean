import Qwe.PaperEightChoice
import Qwe.PaperEightStates2
import Qwe.PaperEightStates3
import Qwe.PaperEightStates4
import Qwe.PaperEightStates5
import Qwe.PaperEightStates6
import Qwe.PaperEightStates7
import Qwe.PaperEightStates8

/-! Finite Check 23(4), on the seven possible numbered diagrams. -/
namespace Qwe.Rauzy.EightPairs.Panel
open Qwe.PaperExchange Qwe.PaperExchange.Overlap Diagram Seven Parity

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

theorem tables {k : Nat} (lo : 2 ≤ k) (hi : k ≤ 8) :
    ∃ (g : Overlap.Table) (rows : Rows), g ∈ eight ∧ g.k = k ∧ Checked g rows ∧
      available g = true := by
  have h : k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 := by omega
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨eight2,rows2,by simp [eight],rfl,checked2,by decide +kernel⟩
  · exact ⟨eight3,rows3,by simp [eight],rfl,checked3,by decide +kernel⟩
  · exact ⟨eight4,rows4,by simp [eight],rfl,checked4,by decide +kernel⟩
  · exact ⟨eight5,rows5,by simp [eight],rfl,checked5,by decide +kernel⟩
  · exact ⟨eight6,rows6,by simp [eight],rfl,checked6,by decide +kernel⟩
  · exact ⟨eight7,rows7,by simp [eight],rfl,checked7,by decide +kernel⟩
  · exact ⟨eight8,rows8,by simp [eight],rfl,checked8,by decide +kernel⟩

theorem exchange {F : Frame} {p : Nat → Point} {l r : Tag} {s : State}
    {k : Nat} {e f : EightPairs.Pair}
    (coord : Coordinates F 8 k p) (reg : Regular F) (lo : 2 ≤ k) (hi : k ≤ 8)
    (ae : Admissible k e) (af : Admissible k f)
    (a : Port F (p e.1) (p e.2) s) (v : Proper s)
    (sl : Parity.Stable l) (sr : Parity.Stable r) (ns : Parity.Unique l r s) :
    ∃ t, Proper t ∧ Port F (p f.1) (p f.2) t ∧
      Cost (17 * SmallSize.bound 7) s t ∧ Cost (17 * SmallSize.bound 7) t s := by
  obtain ⟨g,rows,mem,rfl,pass,avail⟩ := tables lo hi
  obtain ⟨m,_,_,display,_⟩ := id a
  have c : Context g rows F p l r :=
    ⟨mem,pass,lo,hi,coord,reg,display.reversible,sl,sr,m,s,display,ns⟩
  exact c.finish (options_of avail ae) (options_of avail af) a v ns

end Qwe.Rauzy.EightPairs.Panel
