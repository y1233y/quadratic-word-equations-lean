import Qwe.ReturnReduction

namespace Qwe.Rauzy.Return
/-- The part of §12 where every path from the first group to q has
at least two edges. The orders on the positive component are read
directly on the state t after the R step. -/
structure Long (s : State) (e : Act) (t : State) (d r : Bool) (j : Nat) : Prop
    extends Insertion s e t d r j where
  after : pos t r j < pos t r e.2.loser
  prior : Before t (!r) e.2.loser
  remote : ∀ i, Active t i → pos t r i < pos t r j →
    pos t (!r) i < pos t (!r) e.2.loser

def LongTrip (c : Nat) :=
  ∀ {s e t d r j}, Long s e t d r j →
    ∃ z, Proper z ∧ Marked.four z ∧ Cost (c*s.1.length) s z ∧ Cost (c*s.1.length) z s

end Qwe.Rauzy.Return
