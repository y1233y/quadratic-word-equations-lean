import Qwe.MarkerFlow
import Qwe.SmallSize

/-! A step of the contracted graph records the two head directions. -/
namespace Qwe.Rauzy.Markers

def head (s : State) (b : Bool) := if b then s.2 else s.1

def Dart (s : State) (a : Act) : Graph := fun i e j f =>
  ∃ x y u v, head s a.1 = x::u ∧ head s (!a.1) = y::v ∧
    x.name = i ∧ x.sign = e ∧ y.name = j ∧ y.sign = f

abbrev Batch (s : State) (a : Act) (A B : Lists) := ∃ n, Plan (Dart s a) n A B

/-- A path with arbitrary interleavings. Batch also allows the transfer of
several markers without constraining their relative order at the destination.
Only steps with zero or one transferred marker are synthesized inside a
component with two or more active names. Boundary steps are kept verbatim. -/
inductive Trace : State → Lists → State → Lists → Prop where
  | nil {s A} : Trace s A s A
  | cons {s t u A B C a} : Move s a t → Batch s a A B →
      Trace t B u C → Trace s A u C

end Qwe.Rauzy.Markers
