import Qwe.FiniteHeads

/-! §10.1. Names and positions relative to the two negative heads.
All comparisons refer to the original orders. -/
namespace Qwe.Rauzy.Select

def X (s : State) := (names s.1).headD 0
def Y (s : State) := (names s.2).headD 0
def U (s : State) (i : Nat) := (names s.1).idxOf i
def V (s : State) (i : Nat) := (names s.2).idxOf i
def Neg (s : State) (i : Nat) := Negative.negative (forget s) i = true
def Mem (s : State) (i : Nat) := i ∈ names s.1
def Other (s : State) (i : Nat) := Mem s i ∧ i ≠ X s ∧ i ≠ Y s
def Left (s : State) (i : Nat) := U s i < U s (Y s)
def Right (s : State) (i : Nat) := V s i < V s (X s)
def Arm (s : State) (i : Nat) := Other s i ∧ ((Left s i ∧ ¬ Right s i) ∨ (¬ Left s i ∧ Right s i))
def Outer (s : State) (i : Nat) := Other s i ∧ ¬ Left s i ∧ ¬ Right s i
def Both (s : State) (i : Nat) := Other s i ∧ Left s i ∧ Right s i
def Inside (s : State) (i : Nat) := Mem s i ∧ ¬ Outer s i
def Edge (s : State) (i j : Nat) := ¬ (U s i < U s j ↔ V s i < V s j)
def Pre (s : State) (w i : Nat) := (Left s w ∧ U s w < U s i) ∨ (¬ Left s w ∧ V s w < V s i)

def kept (s : State) (l : List Nat) := X s :: Y s :: l
def keep (s : State) (l : List Nat) (i : Nat) := decide (i ∈ kept s l)
def cut (s : State) (l : List Nat) := restrictTo (keep s l) s

/-- Clauses 2–4 of the additional tests, in the original name space. -/
inductive Special (s : State) : List Nat → Prop where
  | outerNeg {w z} : Arm s w → Outer s z → Edge s w z → Neg s z → Special s [w,z]
  | outerPair {w z t} : Arm s w → Outer s z → Outer s t → Edge s z t →
      Edge s w z → ¬ Edge s w t → Special s [w,z,t]
  | same {w z t} : Arm s w → Both s z → Both s t → z ≠ t → Neg s z → Neg s t →
      ¬ Edge s z t → Special s [w,z,t]
  | positive {w z} : Arm s w → Both s z → ¬ Neg s z → (Neg s w ↔ Pre s w z) →
      Special s [w,z]

/-- Values on the two occurrences. A negative name reverses the value. -/
structure Values (s : State) (l : List Nat) (a b : Nat → Int) : Prop where
  top : a (X s) = 1
  bot : b (Y s) = 1
  up : ∀ i ∈ kept s l, -1 ≤ a i ∧ a i ≤ 1
  rel : ∀ i ∈ kept s l, (Neg s i → b i = - a i) ∧ (¬ Neg s i → b i = a i)
  u : ∀ i ∈ kept s l, ∀ j ∈ kept s l, U s i < U s j → a i ≥ a j
  v : ∀ i ∈ kept s l, ∀ j ∈ kept s l, V s i < V s j → b i ≥ b j

end Qwe.Rauzy.Select
