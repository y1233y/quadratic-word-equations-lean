import Qwe.InversionDefs
import Qwe.SelectExtraMap

/-! A projection onto P is described by its two internal names.
Empty tails mean that both opposing heads are in last position. -/
namespace Qwe.Rauzy.Promote
open Select Inversion

structure Shape (s : State) (i j : Nat) : Prop where
  first : ¬Neg s (X s)
  second : ¬Neg s (Y s)
  one : Both s i
  two : Both s j
  minus : Neg s i
  minus' : Neg s j
  up : U s i < U s j
  down : V s i < V s j

def Clear (s : State) : Prop :=
  (∀ i, Mem s i → U s i ≤ U s (Y s)) ∧ (∀ i, Mem s i → V s i ≤ V s (X s))

def Base (s : State) := ∃ i j, Shape s i j

def Five (s : State) := ∃ i j e, Shape s i j ∧ Other s e ∧ e ≠ i ∧ e ≠ j ∧
  Full (mat s) [X s,Y s,i,j,e]

def Case5 : Prop := ∀ {s : State}, Proper s → s.1.length = 5 → Base s →
  (∃ e, Arm s e) → ∃ as t, Path s as t ∧ as.length ≤ 10 ∧ Clear t ∧ Base t

def Case6 : Prop := ∀ {s : State}, Proper s → s.1.length = 6 → Clear s → Base s →
  Full (mat s) (names s.1) → ∃ as t, Path s as t ∧ as.length ≤ 13 ∧ Clear t ∧ Five t

end Qwe.Rauzy.Promote
