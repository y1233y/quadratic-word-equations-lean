import Std

/-!
Basic definitions for §§2–3 of Quadratic Word Equation is NP-complete.
Names and letters are natural numbers in disjoint constructors.
The valuations here range over words of arbitrary natural-number letters.
-/
namespace Qwe

inductive Sym where
  | var (x : Nat)
  | con (c : Nat)
  deriving DecidableEq, Repr

abbrev Word := List Sym
abbrev Eqn := Word × Word
abbrev Val := Nat → List Nat

def image (h : Val) : Sym → List Nat
  | .var x => h x
  | .con c => [c]

def eval (h : Val) (u : Word) := u.flatMap (image h)

def Solves (h : Val) (e : Eqn) : Prop := eval h e.1 = eval h e.2
def Sat (e : Eqn) : Prop := ∃ h, Solves h e

def subst (x : Nat) (w : Word) (u : Word) : Word :=
  u.flatMap (fun a => if a = .var x then w else [a])

def erase (x : Nat) (u : Word) := subst x [] u
def ext (x : Nat) (y : Sym) (u : Word) := subst x [y, .var x] u

inductive Step : Eqn → Eqn → Prop where
  | eraseL {x : Nat} {u v : Word} :
      Step (.var x :: u, v) (erase x u, erase x v)
  | eraseR {x : Nat} {u v : Word} :
      Step (u, .var x :: v) (erase x u, erase x v)
  | cancel {y : Sym} {u v : Word} :
      Step (y :: u, y :: v) (u, v)
  | extendL {x : Nat} {y : Sym} {u v : Word} (hne : y ≠ .var x) :
      Step (.var x :: u, y :: v) (.var x :: ext x y u, ext x y v)
  | extendR {x : Nat} {y : Sym} {u v : Word} (hne : y ≠ .var x) :
      Step (y :: u, .var x :: v) (ext x y u, .var x :: ext x y v)

inductive Steps : Eqn → Eqn → Prop where
  | refl (e : Eqn) : Steps e e
  | cons {e f g : Eqn} : Step e f → Steps f g → Steps e g

def size (e : Eqn) := e.1.length + e.2.length
end Qwe

namespace Qwe
inductive Path : Nat → Eqn → Eqn → Prop where
  | nil (e : Eqn) : Path 0 e e
  | cons {k : Nat} {e f g : Eqn} : Step e f → Path k f g → Path (k+1) e g
end Qwe
