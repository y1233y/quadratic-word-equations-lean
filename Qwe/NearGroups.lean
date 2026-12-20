import Qwe.NearNormal

/-! The three reversed groups from §14.2, with fixed names for the
four anchors and the optional positive singleton. -/
namespace Qwe.Rauzy.Near

def groups (z : Bool) (u v w : Row) : State :=
  (A :: ((if z then [Z] else []) ++ u ++ B₀ :: (v ++ C₀ :: (w ++ [D]))),
   D :: ((if z then [Z] else []) ++ w.reverse ++ B₁ :: (v.reverse ++ C₁ :: (u.reverse ++ [A]))))

@[simp] theorem groups_normal (z : Bool) (v : Row) : groups z [] v [] = normal z v := by
  simp [groups,normal]

end Qwe.Rauzy.Near
