import Qwe.PromoteDefs

/-! A full five-name pattern with a distinguished fifth name. It
is active when this name is adjacent to at least one of the heads,
and internal when it is adjacent to both. -/
namespace Qwe.Rauzy.Promote
open Select Inversion

def Internal (s : State) := ∃ i j e, Shape s i j ∧ Both s e ∧ e ≠ i ∧ e ≠ j ∧
  Full (mat s) [X s,Y s,i,j,e]

def ActiveFive (s : State) := ∃ i j e, Shape s i j ∧ Other s e ∧ Inside s e ∧
  e ≠ i ∧ e ≠ j ∧ Full (mat s) [X s,Y s,i,j,e]

end Qwe.Rauzy.Promote
