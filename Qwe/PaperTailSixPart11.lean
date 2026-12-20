import Qwe.PaperTailSixData

/-! §11.1. Six-name inputs with a nonempty tail and all witnesses
of equal traversal direction outside the interior. The lists are
certificates for the same exchange graphs as Appendix A.2. -/
namespace Qwe.Rauzy.PaperChord.TailSix
open PaperSix
set_option maxRecDepth 16384
set_option maxHeartbeats 42000000

set_option Elab.async false
private theorem block0 : Inner.table ((row11.drop 0).take 4)
    ((paths11.drop 0).take 4) = true := by decide +kernel
private theorem block4 : Inner.table ((row11.drop 4).take 4)
    ((paths11.drop 4).take 4) = true := by decide +kernel
private theorem block8 : Inner.table ((row11.drop 8).take 4)
    ((paths11.drop 8).take 4) = true := by decide +kernel

theorem check11 : Inner.table row11 paths11 = true := by
  refine Inner.joinBlocks 4 block0 ?_
  refine Inner.joinBlocks 4 block4 ?_
  refine Inner.joinBlocks 4 block8 ?_
  rfl

end Qwe.Rauzy.PaperChord.TailSix
