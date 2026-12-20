import Qwe.ChainsContract

/-! Inserting a two-cell chain into an earlier expansion. The inserted
marker is reversed exactly when its variable occurred negatively in
the older chain, independently of the sign of the whole occurrence. -/
namespace Qwe.Rauzy.Chains.Merge

open Shuffle
structure Split where
  x : Cell
  y : Cell
  h : Signed.Row

namespace Split

variable (A : Split)
def parts (i : Nat) (s : Bool) : Links :=
  if i = A.y.name then
    [if s then ⟨A.y.name,!A.y.sign,Signed.bar A.x.gap,Signed.bar A.h⟩
     else ⟨A.x.name,A.x.sign,A.x.gap,A.h⟩]
  else []

def tail (i : Nat) (s : Bool) : Cell :=
  if i = A.y.name then
    (if s then ⟨A.x.name,!A.x.sign,[]⟩ else A.y)
  else ⟨i,s,[]⟩

def reroute (z : Link) : Links :=
  let t := A.tail z.name z.sign
  A.parts z.name z.sign ++ [⟨t.name,t.sign,z.top,z.bottom⟩]

def push (D : Deck) : Deck :=
  ⟨fun i => (D.links i).flatMap A.reroute ++ A.parts (D.last i).name (D.last i).sign,
   fun i => A.tail (D.last i).name (D.last i).sign⟩

theorem direct (b : Bool) (i : Nat) (s : Bool) (g : Signed.Row) :
    chain false (atoms b (A.parts i s)) (A.tail i s) g =
      (merged A.x A.y A.h).read b ⟨i,s,g⟩ := by
  by_cases e : i = A.y.name <;> cases s <;> cases b <;>
    simp [parts,tail,atoms,project,Deck.read,merged,chain,e]

theorem reverse (b : Bool) (i : Nat) (s : Bool) (g : Signed.Row) :
    chain true (atoms b (A.parts i s)) (A.tail i s) g =
      (merged A.x A.y A.h).read b ⟨i,!s,g⟩ := by
  by_cases e : i = A.y.name <;> cases s <;> cases b <;>
    simp [parts,tail,atoms,project,Deck.read,merged,chain,e]

private theorem reverse_append (p q : Row) (z t : Cell) (g : Signed.Row) :
    chain true (p ++ z::q) t g =
      chain true q t (Signed.bar z.gap) ++ chain true p z g := by
  induction p generalizing g with
  | nil => rfl
  | cons c p ih => simp only [List.cons_append,chain,ih,List.append_assoc]

private theorem at_end (p : Row) (t : Cell) (h g : Signed.Row) :
    chain true p ⟨t.name,t.sign,h⟩ g = chain true p t g := by
  induction p generalizing g with
  | nil => rfl
  | cons c p ih => simp only [chain,ih]

theorem lift (b d : Bool) (p : Links) (t : Cell) (g : Signed.Row) :
    chain d (atoms b (p.flatMap A.reroute ++ A.parts t.name t.sign))
        (A.tail t.name t.sign) g =
      (chain d (atoms b p) t g).flatMap ((merged A.x A.y A.h).read b) := by
  induction p generalizing g with
  | nil =>
    cases d
    · simpa [atoms,chain] using A.direct b t.name t.sign g
    · simpa [atoms,chain] using A.reverse b t.name t.sign g
  | cons c p ih =>
    let z := A.tail c.name c.sign
    let w : Cell := ⟨z.name,z.sign,(project b c).gap⟩
    let q := atoms b (p.flatMap A.reroute ++ A.parts t.name t.sign)
    have eq : atoms b ((c::p).flatMap A.reroute ++ A.parts t.name t.sign) =
        atoms b (A.parts c.name c.sign) ++ w :: q := by
      simp [atoms,reroute,List.append_assoc,q,w,z,project]
    rw [eq,show atoms b (c::p) = project b c :: atoms b p from rfl]
    cases d with
    | false =>
      have sub := A.direct b c.name c.sign (project b c).gap
      rw [chain] at sub
      change atoms b (A.parts c.name c.sign) ++ [w] =
        (merged A.x A.y A.h).read b (project b c) at sub
      simp only [chain,List.append_assoc,List.cons_append,List.flatMap_cons,← sub] at ih ⊢
      rw [← ih]
      simp [q]
    | true =>
      have sub := A.reverse b c.name c.sign g
      rw [reverse_append,show chain true (project b c :: atoms b p) t g =
        chain true (atoms b p) t (Signed.bar (project b c).gap) ++
          [⟨c.name,!c.sign,g⟩] from rfl,List.flatMap_append,
        List.flatMap_cons,List.flatMap_nil,List.append_nil]
      exact congr (congrArg List.append (ih _)) ((at_end _ z (project b c).gap g).trans sub)

theorem push_expand (D : Deck) (s : State) :
    (A.push D).expand s = (merged A.x A.y A.h).expand (D.expand s) := by
  have row (b : Bool) (u : Row) :
      u.flatMap ((A.push D).read b) =
      (u.flatMap (D.read b)).flatMap ((merged A.x A.y A.h).read b) := by
    rw [List.flatMap_assoc]
    congr 1
    funext x
    exact A.lift b x.sign (D.links x.name) (D.last x.name) x.gap
  exact Prod.ext (row false s.1) (row true s.2)

end Split
end Qwe.Rauzy.Chains.Merge
