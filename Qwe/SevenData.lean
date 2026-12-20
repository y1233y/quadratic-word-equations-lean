import Qwe.SevenPart0
import Qwe.SevenPart1
import Qwe.SevenPart2
import Qwe.SevenPart3
import Qwe.SevenPart4
import Qwe.SevenPart5
import Qwe.SevenPart6
import Qwe.SevenPart7

namespace Qwe.Rauzy.Seven

theorem partition : Entry.orders 5 = (((portion0 ++ portion1) ++ (portion2 ++ portion3)) ++ ((portion4 ++ portion5) ++ (portion6 ++ portion7))) := by
  decide +kernel

theorem coverage : Checked (Entry.orders 5) 412 476 1406 := by
  rw [partition]
  exact (merge (merge (merge covered0 covered1) (merge covered2 covered3)) (merge (merge covered4 covered5) (merge covered6 covered7)))

end Qwe.Rauzy.Seven
