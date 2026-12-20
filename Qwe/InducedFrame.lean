import Qwe.InducedData

namespace Qwe.Rauzy.Return.Induced
abbrev Links := List (Nat × Nat)

def upper (ps : Links) : List Nat := ps.flatMap fun p => [p.2,p.1]

def lower (x a : Nat) (o : Option Nat) : Links → List Nat
  | [] => match o with
    | none => [x,a]
    | some b => [b,a,x]
  | (b,c)::ps => b::a::lower x c o ps

def top (x a t y : Nat) (o : Option Nat) (ps : Links) := x::a::t::(upper ps ++ y::o.toList)
def bot (x a t y : Nat) (o : Option Nat) (ps : Links) := y::(lower x a o ps ++ [t])

structure FrameOrder (s : State) (r : Bool) (x a t y : Nat) (o : Option Nat) (ps : Links) : Prop where
  first : x = head s r
  second : y = head s (!r)
  mem : top x a t y o ps ⊆ names s.1
  up : (top x a t y o ps).Pairwise (fun i j => pos s r i < pos s r j)
  dn : (bot x a t y o ps).Pairwise (fun i j => pos s (!r) i < pos s (!r) j)
  nx : Select.Neg s x
  ny : Select.Neg s y
  nt : Select.Neg s t
  posi : ∀ i ∈ a :: (upper ps ++ o.toList), Positive s i
  longEnough : ps ≠ [] ∨ o ≠ none

def pathCost (K : Nat) := K + SmallSize.bound 7
end Qwe.Rauzy.Return.Induced
