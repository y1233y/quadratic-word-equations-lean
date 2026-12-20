import Qwe.Rauzy

/-! Positive names in the first common prefix block (§6.6). -/
namespace Qwe.Rauzy

def posName (s : State) (i : Nat) := !(Negative.negative (forget s) i)

def positiveOrder (s : State) (u : Row) := (names u).filter (posName s)

def HasPositiveHead (s : State) : Prop :=
  ∃ j, ((names s.1).head? = some j ∨ (names s.2).head? = some j) ∧ posName s j = true

def Active (s : State) (i : Nat) : Prop :=
  HasPositiveHead s ∧ ∀ k, 0 < k →
    ((positiveOrder s s.1).take k).Perm ((positiveOrder s s.2).take k) →
      i ∈ (positiveOrder s s.1).take k

end Qwe.Rauzy
