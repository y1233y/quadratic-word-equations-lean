import Qwe.Accepting
import Qwe.Segments
import Qwe.Reduction

/-! Tagged equations and a prescribed target, §3.2. -/
namespace Qwe.Endpoint
abbrev Letter := Sym × Nat
abbrev Row := List Letter
abbrev Pair := Row × Row
abbrev Pads := Sym → List Nat
def flat (s : Pair) := s.1 ++ s.2
def erase (s : Pair) : Eqn := (s.1.map Prod.fst,s.2.map Prod.fst)
def keys (s : Pair) := (flat s).map Prod.snd
def twice (s : Pair) (x : Nat) := occ x ((flat s).map Prod.fst) = 2
def Clean (s : Pair) (p : Pads) :=
  (∀ c, p (.con c) = []) ∧ (∀ i, p (.var i) ≠ [] → twice s i)
def expand (p : Pads) (u : Row) := u.flatMap fun a => p a.1 ++ [a.2]
def Holds (s t : Pair) (p : Pads) (w : List Nat) :=
  Clean s p ∧ expand p s.1 = w ++ t.1.map Prod.snd ∧ expand p s.2 = w ++ t.2.map Prod.snd
def ins (i : Nat) (y : Letter) (u : Row) :=
  u.flatMap fun a => if a.1 = .var i then [y,a] else [a]
inductive Turn : Pair → Pair → Prop where
  | left {i k : Nat} {y : Letter} {u v : Row}
      (ne : y.1 ≠ .var i) (two : twice ((.var i,k)::u,y::v) i) :
      Turn ((.var i,k)::u,y::v) ((.var i,k)::ins i y u,ins i y v)
  | right {i k : Nat} {y : Letter} {u v : Row}
      (ne : y.1 ≠ .var i) (two : twice (y::u,(.var i,k)::v) i) :
      Turn (y::u,(.var i,k)::v) (ins i y u,(.var i,k)::ins i y v)
inductive Route : Pair → Pair → Prop where
  | nil (s) : Route s s
  | cons {s t f} : Turn s t → Route t f → Route s f

def wt (p : Pads) (x : Sym) := (p x).length + 1

end Qwe.Endpoint
