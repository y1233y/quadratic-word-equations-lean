import Qwe.PaperInnerBatch6

/-! §11.1. Group 7 of the six-name paths, checked separately to bound memory. -/
namespace Qwe.Rauzy.PaperChord.Inner
open PaperSix
set_option maxHeartbeats 40000000
set_option maxRecDepth 16384

set_option Elab.async false
private theorem block0 : Inner.table ((rows7.drop 0).take 4)
    ((legs7.drop 0).take 4) = true := by decide +kernel
private theorem block4 : Inner.table ((rows7.drop 4).take 4)
    ((legs7.drop 4).take 4) = true := by decide +kernel
private theorem block8 : Inner.table ((rows7.drop 8).take 4)
    ((legs7.drop 8).take 4) = true := by decide +kernel
private theorem block12 : Inner.table ((rows7.drop 12).take 4)
    ((legs7.drop 12).take 4) = true := by decide +kernel

theorem test7 : Inner.table rows7 legs7 = true := by
  refine Inner.joinBlocks 4 block0 ?_
  refine Inner.joinBlocks 4 block4 ?_
  refine Inner.joinBlocks 4 block8 ?_
  refine Inner.joinBlocks 4 block12 ?_
  rfl

end Qwe.Rauzy.PaperChord.Inner
