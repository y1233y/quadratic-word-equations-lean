import Qwe.SevenCount

/-! The value of μ can be read directly from any regular display.
The cycle count is transferred by the coloring argument of §9. -/
namespace Qwe.Rauzy.Near
open Diagram Marked

theorem frame_rank {F : Frame} {m : Place} {s : State} (v : Proper s)
    (d : Displays F m s) (r : Regular F) :
    mu s = F.points.length / 2 - (classes F).length := by
  have n : F.points.length = 2 * s.1.length := by
    simpa [Frame.points] using d.top.length_eq.symm.trans (gaps_length ..)
  rw [mu_eq v.1 v.2.1,Seven.count_classes v d r,n]
  omega

end Qwe.Rauzy.Near
