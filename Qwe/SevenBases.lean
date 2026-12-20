import Qwe.PaperInterleave
import Qwe.SevenRoutes
import Qwe.SevenParity
import Qwe.SevenVisit

/-! The connection on a common fourteen-point diagram. Compare the
representatives on the given points, preserving both orientations
of every gap. No connectedness assumption on the move graph is used. -/
namespace Qwe.Rauzy.Seven
open Parity Diagram

variable {l r : Tag} {s t u v : State} {a b k : Nat}

/-- The two matchings and their directed gap labels agree. -/
def Shared (s t : State) : Prop :=
  ∃ F m n, Regular F ∧ Displays F m s ∧ Displays F n t

structure PairOn (l r : Tag) (s t : State) : Prop where
  first : Proper s
  second : Proper t
  stable : Parity.Stable l
  stable' : Parity.Stable r
  left : Parity.Unique l r s
  right : Parity.Unique l r t
  shared : Shared s t

theorem PairOn.symm (c : PairOn l r s t) : PairOn l r t s := by
  obtain ⟨F,m,n,reg,d,e⟩ := c.shared
  exact ⟨c.second,c.first,c.stable,c.stable',c.right,c.left,⟨F,n,m,reg,e,d⟩⟩

theorem PairOn.follow (c : PairOn l r s t)
    (vu : Proper u) (vv : Proper v) (left : Cost a s u) (right : Cost b t v) :
    PairOn l r u v := by
  obtain ⟨F,m,n,reg,d,e⟩ := c.shared
  obtain ⟨m',d'⟩ := (left.displays c.first.1).mp ⟨m,d⟩
  obtain ⟨n',e'⟩ := (right.displays c.second.1).mp ⟨n,e⟩
  exact ⟨vu,vv,c.stable,c.stable',left.unique c.stable c.stable' c.left,
    right.unique c.stable c.stable' c.right,⟨F,m',n',reg,d',e'⟩⟩

theorem PairOn.agree (c : PairOn l r s t) (eq : I l r s = I l r t)
    (left : Cost a s u) (right : Cost b t v) : I l r u = I l r v := by
  rw [←left.interleaved c.first.1 c.stable c.stable' c.left,eq,
    right.interleaved c.second.1 c.stable c.stable' c.right]

theorem PairOn.same_size (c : PairOn l r s t) : s.1.length = t.1.length := by
  obtain ⟨_,_,_,_,d,e⟩ := c.shared
  have len := d.top.length_eq.trans e.top.length_eq.symm
  rw [gaps_length,gaps_length] at len
  omega

theorem PairOn.representatives (c : PairOn l r s t) (eq : I l r s = I l r t)
    (cy : Marked.cycles s = 1) {i j : Bool}
    (a : Bare (Finite.state (rep i)) s) (b : Bare (Finite.state (rep j)) t) :
    Equivalent s t := by
  obtain ⟨F,m,n,reg,d,e⟩ := c.shared
  have ij : i = j := by
    cases i <;> cases j
    · rfl
    · exact False.elim (different reg d e c.first c.second c.stable c.stable' c.left a b eq)
    · exact False.elim (different reg e d c.second c.first c.stable c.stable' c.right b a eq.symm)
    · rfl
  subst j
  exact cycle_rigid reg (Marked.connected_of_one_cycle c.first cy d reg)
    c.first c.second d e (Equivalent.trans (Equivalent.symm a) b)

theorem bases_of_check (all : Checked (Entry.orders 5) 412 476 1406)
    (c : PairOn l r s t) (eq : I l r s = I l r t) (x : Marked.Q s) (y : Marked.Q t) :
    Cost (SmallSize.bound 7) s t := by
  obtain ⟨_,u,_,_,p,_,vu,a⟩ := reduce all x
  obtain ⟨_,v,_,_,q,back,vv,b⟩ := reduce all y
  have left := Cost.of_path p
  have right := Cost.of_path q
  have cy : Marked.cycles u = 1 := by
    rw [Marked.cycles,←Marked.frame_eq (Linked.edge c.first vu left)]
    exact x.2.2.1
  have same := (c.follow vu vv left right).representatives (c.agree eq left right) cy a b
  exact cap c.first.1 x.2.1 ((left.trans same.cost).trans (Cost.of_path back))

/-- Extract the two bases by actual out-and-back paths. A connection
between them can then be used in the specified forward direction. -/
theorem through_opened (c : PairOn l r s t) (eq : I l r s = I l r t)
    (x : Marked.seven s) (y : Marked.seven t)
    (join : ∀ {u v}, PairOn l r u v → I l r u = I l r v →
      u.1.length = s.1.length → Opened u → Opened v → Cost k u v) :
    Cost (SmallSize.bound 7 + k + SmallSize.bound 7) s t := by
  obtain ⟨u,_,_,p,_,vu,ou,lo,_⟩ := visit c.first x
  obtain ⟨v,_,_,q,back,vv,ov,_,hi⟩ := visit c.second y
  have left := (Cost.of_path p).mono lo
  have right := Cost.of_path q
  have mid := join (c.follow vu vv left right) (c.agree eq left right) p.length.symm ou ov
  exact (left.trans mid).trans ((Cost.of_path back).mono hi)

end Qwe.Rauzy.Seven
