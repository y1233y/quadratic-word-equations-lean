import Qwe.FiveSixData
import Qwe.PromoteEnds

/-! The two finite steps of §10.3, in normalized coordinates.
Each conclusion is a directed path, with no return assumption. -/
namespace Qwe.Rauzy.Promote
open Select Finite Inversion

variable {p : Local.Row}

theorem five (v : Proper (state p)) (n : p.length = 5) (base : Base (state p))
    (h : ∃ e, Arm (state p) e) :
    ∃ d q, Local.Path p d q ∧ d ≤ 10 ∧ Clear (state q) ∧ Base (state q) :=
  Check.five_checked p (Check.covers5 v n base h) (fun impossible => by contradiction)

theorem six (v : Proper (state p)) (n : p.length = 6) (clear : Clear (state p))
    (base : Base (state p)) (full : Full (mat (state p)) (names (state p).1)) :
    ∃ d q, Local.Path p d q ∧ d ≤ 13 ∧ Clear (state q) ∧ Five (state q) :=
  Check.six_checked p (Check.covers6 base (ends v n clear base)) (fun _ => full)

end Qwe.Rauzy.Promote
