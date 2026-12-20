import Qwe.PaperInnerFirst
import Qwe.PaperInnerLast

/-! §11.1. Verify the input enumeration and all return paths for
the same-direction criterion using only the raw rows and guides of
the existing six-name certificate. -/
namespace Qwe.Rauzy.PaperChord.Inner
open PaperSix
set_option maxHeartbeats 40000000
set_option maxRecDepth 16384

/-- Split the enumeration at the two possible lower heads to keep
the kernel's peak memory independent of the combined list. -/
private theorem head5 :
    Inner.rowGroup 5 Promote.Check.swap56 = rows0 ++ rows1 ++ rows2 ++ rows3 := by
  decide +kernel

private theorem head6 :
    Inner.rowGroup 6 id = rows4 ++ rows5 ++ rows6 ++ rows7 := by
  decide +kernel

theorem enumerated :
    Inner.inputs = rows0 ++ rows1 ++ rows2 ++ rows3 ++ rows4 ++ rows5 ++ rows6 ++ rows7 := by
  rw [Inner.inputs,head5,head6]
  simp only [List.append_assoc]

theorem checked (p : Local.Row) (m : p ∈ Inner.inputs) : Lifted p ∧ Inner.Loop p := by
  rw [enumerated] at m
  simp only [List.mem_append] at m
  rcases m with m|m
  case inr => exact Inner.verify_all Inner.test7 p m
  rcases m with m|m
  case inr => exact Inner.verify_all Inner.test6 p m
  rcases m with m|m
  case inr => exact Inner.verify_all Inner.test5 p m
  rcases m with m|m
  case inr => exact Inner.verify_all Inner.test4 p m
  rcases m with m|m
  case inr => exact Inner.verify_all Inner.test3 p m
  rcases m with m|m
  case inr => exact Inner.verify_all Inner.test2 p m
  rcases m with m|m
  case inr => exact Inner.verify_all Inner.test1 p m
  exact Inner.verify_all Inner.test0 p m
end Qwe.Rauzy.PaperChord.Inner
