import Qwe.SelectOrder
import Qwe.Chords

/-! The binary matrix of a signed permutation. It records inversions
off the diagonal, and opposite occurrence signs on the diagonal. -/
namespace Qwe.Rauzy.Inversion

open Select
abbrev Matrix := Nat → Nat → Bool
abbrev Bits := Nat → Bool

def mat (s : State) (i j : Nat) : Bool :=
  if i = j then Negative.negative (forget s) i
  else decide (U s j < U s i) ^^ decide (V s j < V s i)

def dot (M : Matrix) (l : List Nat) (x : Bits) (i : Nat) : Bool :=
  Chords.parity l (fun j => M i j && x j)

def Kernel (M : Matrix) (l : List Nat) (x : Bits) := ∀ i ∈ l, dot M l x i = false

def Full (M : Matrix) (l : List Nat) := ∀ x, Kernel M l x → ∀ i ∈ l, x i = false

def Symm (M : Matrix) (l : List Nat) := ∀ i ∈ l, ∀ j ∈ l, M i j = M j i

/-- Any specification of bits outside the pivot set can be completed
to a kernel vector. -/
def Spans (M : Matrix) (l p : List Nat) :=
  ∀ x : Bits, ∃ y : Bits, Kernel M l y ∧ ∀ i ∈ l, i ∉ p → y i = x i

end Qwe.Rauzy.Inversion
