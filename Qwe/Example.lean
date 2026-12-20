import Qwe.Verifier
import Qwe.Recover

/-! The two assignments of §4.3–4.4. The point numbering in the short
case follows the recovered word aabaa. The two a-path y edges have
their intrinsic directions aligned by the single nonempty slot Z₁. -/
namespace Qwe.Example
open Recover

def dual : Signed.Sys :=
  [ ([(.con 2,false), (.var 3,true), (.con 1,false), (.var 1,true)],
      [(.var 1,false), (.con 1,false), (.con 2,true), (.var 2,true)]),
    ([(.var 2,false)],[(.var 3,false)]) ]

def z (long : Bool) : Signed.Assignment
  | 1 => [(2,false)]
  | 2 | 3 => if long then [(2,false),(1,true)] else []
  | _ => []

def h (long : Bool) : Val
  | 1 => if long then [1,2,1] else [1]
  | 2 => if long then [1,1,2,1] else [1,1]
  | _ => []

theorem balanced : Signed.Balanced dual := by
  intro x
  by_cases h1 : x = 1
  · subst x; decide
  by_cases h2 : x = 2
  · subst x; decide
  by_cases h3 : x = 3
  · subst x; decide
  simp [dual,occ,Ne.symm h1,Ne.symm h2,Ne.symm h3]

theorem both (long : Bool) :
    Signed.Solves (z long) dual ∧ Solves (h long) sample ∧
    Signed.H (z long) dual + 2 = (eval (h long) sample.1).length := by
  constructor
  · intro e m
    simp only [dual,List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl | rfl <;> cases long <;> rfl
  · cases long <;> exact ⟨rfl,rfl⟩

def line (n : Nat) : Links where
  points := List.range n
  next i := if i+1 < n then some (i+1) else none
  closed := by
    intro x y _ edge
    split at edge
    · simp at edge
      apply List.mem_range.mpr; omega
    · contradiction
  unique := by
    intro x y z _ _ a b
    split at a <;> split at b <;> simp_all <;> omega

def letter (i : Nat) := if i = 2 then 2 else 1

theorem five_vertices :
    Routed (line 5) letter (h false) [sample] [0] := by
  refine .cons ?_ (by simp) ?_ ?_ .nil
  · constructor
    · decide
    · intro i _ hi
      simp [line] at hi
  · exact .cons (.cons (.nil (some 1))) (.cons (.cons (.nil (some 2)))
      (.cons (.cons (.nil (some 3))) (.cons (.cons (.nil (some 4)))
        (.cons (.cons (.nil none)) .nil))))
  · exact .cons (.cons (.cons (.nil (some 2)))) (.cons (.cons (.nil (some 3)))
      (.cons (.cons (.cons (.nil none))) .nil))

theorem short_recovery :
    sysSolves (h false) [sample] ∧ common (h false) [sample] ≤ 5 :=
  recover five_vertices

end Qwe.Example
