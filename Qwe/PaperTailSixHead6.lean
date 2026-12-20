import Qwe.PaperTailSixData
import Qwe.PaperTailSixRows

/-! §11.1. Six-name inputs with a nonempty tail and all witnesses
of equal traversal direction outside the interior. The lists are
certificates for the same exchange graphs as Appendix A.2. -/
namespace Qwe.Rauzy.PaperChord.TailSix
open PaperSix
set_option maxRecDepth 16384
set_option maxHeartbeats 42000000

theorem group6 : group 6 swap6 = row10 ++ row11 ++ row12 ++ row13 ++ row14 ++ row15 := by decide +kernel

end Qwe.Rauzy.PaperChord.TailSix
