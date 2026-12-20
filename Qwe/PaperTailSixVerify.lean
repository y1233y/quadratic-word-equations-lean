import Qwe.PaperTailSixPart0
import Qwe.PaperTailSixPart1
import Qwe.PaperTailSixPart2
import Qwe.PaperTailSixPart3
import Qwe.PaperTailSixPart4
import Qwe.PaperTailSixPart5
import Qwe.PaperTailSixPart6
import Qwe.PaperTailSixPart7
import Qwe.PaperTailSixPart8
import Qwe.PaperTailSixPart9
import Qwe.PaperTailSixPart10
import Qwe.PaperTailSixPart11
import Qwe.PaperTailSixPart12
import Qwe.PaperTailSixPart13
import Qwe.PaperTailSixPart14
import Qwe.PaperTailSixPart15
import Qwe.PaperTailSixHead4
import Qwe.PaperTailSixHead5
import Qwe.PaperTailSixHead6

/-! §11.1. Six-name inputs with a nonempty tail and all witnesses
of equal traversal direction outside the interior. The lists are
certificates for the same exchange graphs as Appendix A.2. -/
namespace Qwe.Rauzy.PaperChord.TailSix
open PaperSix
set_option maxRecDepth 16384
set_option maxHeartbeats 42000000

theorem checked (p : Local.Row) (m : p ∈ inputs) : Lifted p ∧ Inner.Loop p := by
  rw [inputs,group4,group5,group6] at m
  simp only [List.mem_append] at m
  rcases m with m|m
  case inr =>
    rcases m with m|m
    case inr => exact Inner.verify_all check15 p m
    rcases m with m|m
    case inr => exact Inner.verify_all check14 p m
    rcases m with m|m
    case inr => exact Inner.verify_all check13 p m
    rcases m with m|m
    case inr => exact Inner.verify_all check12 p m
    rcases m with m|m
    case inr => exact Inner.verify_all check11 p m
    exact Inner.verify_all check10 p m
  rcases m with m|m
  case inr =>
    rcases m with m|m
    case inr => exact Inner.verify_all check9 p m
    rcases m with m|m
    case inr => exact Inner.verify_all check8 p m
    rcases m with m|m
    case inr => exact Inner.verify_all check7 p m
    rcases m with m|m
    case inr => exact Inner.verify_all check6 p m
    rcases m with m|m
    case inr => exact Inner.verify_all check5 p m
    exact Inner.verify_all check4 p m
  rcases m with m|m
  case inr => exact Inner.verify_all check3 p m
  rcases m with m|m
  case inr => exact Inner.verify_all check2 p m
  rcases m with m|m
  case inr => exact Inner.verify_all check1 p m
  exact Inner.verify_all check0 p m

end Qwe.Rauzy.PaperChord.TailSix
