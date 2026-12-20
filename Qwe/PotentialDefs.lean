import Qwe.SignedStep

/-! §5.4. Missing common prefixes of the internal variable orders. -/
namespace Qwe.Signed

def internal (e : Row × Row) (x : Nat) : Bool :=
  decide (0 < count x e.1 ∧ 0 < count x e.2)

def selected (p : Nat → Bool) : Token → Option Nat
  | (.var x,_) => if p x then some x else none
  | (.con _,_) => none

def order (e : Row × Row) (u : Row) : List Nat :=
  u.filterMap (selected (internal e))

def Common (u v : List Nat) (k : Nat) : Prop := (u.take k).Perm (v.take k)

def missing (u v : List Nat) (k : Nat) := decide (¬ (u.take k).Perm (v.take k))

def prefixPotential (u v : List Nat) : Nat :=
  (List.range' 1 u.length).countP (missing u v)

def potential (e : Row × Row) := prefixPotential (order e e.1) (order e e.2)

end Qwe.Signed
