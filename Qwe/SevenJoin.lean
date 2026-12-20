import Qwe.PaperSevenRoutes
import Qwe.SevenData
import Qwe.SevenBases
import Qwe.EquivalentExpand

/-! Lemma 19(2) on seven names, and the last lifting step of §9.
The bound is absolute even after all commonly deleted pairs are restored. -/
namespace Qwe.Rauzy.Seven
open Parity
variable {l r : Tag} {s t u v : State} {d : Expansion}

theorem bases (c : PairOn l r s t) (eq : I l r s = I l r t)
    (x : Marked.Q s) (y : Marked.Q t) : Cost (SmallSize.bound 7) s t :=
  by
    obtain ⟨_,u,_,_,left,_,vu,a⟩ := paper_reduce_cost x
    obtain ⟨_,v,_,_,right,back,vv,b⟩ := paper_reduce_cost y
    have cy : Marked.cycles u = 1 := by
      rw [Marked.cycles,←Marked.frame_eq (Linked.edge c.first vu left)]
      exact x.2.2.1
    have same := (c.follow vu vv left right).representatives (c.agree eq left right) cy a b
    exact cap c.first.1 x.2.1 ((left.trans same.cost).trans back)

theorem on_seven (c : PairOn l r s t) (eq : I l r s = I l r t)
    (n : s.1.length = 7) (x : Marked.seven s) (y : Marked.seven t) :
    Cost (SmallSize.bound 7) s t := by
  apply cap c.first.1 n
  apply through_opened (k := SmallSize.bound 7) c eq x y
  intro u v pair h len ou ov
  have size := len.trans n
  exact bases pair h (at_seven pair.first ou size)
    (at_seven pair.second ov (pair.same_size.symm.trans size))

/-- Under the seven marks, parity is both necessary and sufficient.
The forward implication uses the origin and direction of every gap. -/
theorem on_seven_iff (c : PairOn l r s t) (n : s.1.length = 7)
    (x : Marked.seven s) (y : Marked.seven t) :
    I l r s = I l r t ↔
      Cost (SmallSize.bound 7) s t ∧ Cost (SmallSize.bound 7) t s :=
  ⟨fun eq => ⟨on_seven c eq n x y,on_seven c.symm eq.symm (c.same_size.symm.trans n) y x⟩,
    fun h => h.1.interleaved c.first.1 c.stable c.stable' c.left⟩

/-- Reduction by the same pairs on both sides. The table is allowed
to contain arbitrarily many hidden names and arbitrary gap words. -/
structure Reduction (d : Expansion) (a b : Tag) (s t : State) : Prop where
  pair : PairOn a b s t
  common : Common d a b s t

theorem Reduction.parity {a b : Tag} (red : Reduction d a b s t)
    (full : PairOn l r (expandState d s) (expandState d t))
    (h : I l r (expandState d s) = I l r (expandState d t)) : I a b s = I a b t :=
  (equal_iff red.pair.first.1 red.pair.second.1 full.first.1 full.second.1 red.pair.left
    full.left full.right full.stable full.stable' red.common).mp h

def CommonBase (u v : State) : Prop :=
  ∃ s t d a b, Marked.Q s ∧ Marked.Q t ∧ Reduction d a b s t ∧
    expandState d s = u ∧ expandState d t = v

theorem CommonBase.symm (c : CommonBase u v) : CommonBase v u := by
  obtain ⟨s,t,d,a,b,x,y,⟨pair,ns,tr,⟨F,p,q⟩,⟨G,g,h⟩⟩,e,f⟩ := c
  exact ⟨t,s,d,a,b,y,x,⟨pair.symm,ns.symm,tr.symm,⟨F,q,p⟩,⟨G,h,g⟩⟩,f,e⟩

theorem common_base (c : PairOn l r u v) (eq : I l r u = I l r v)
    (h : CommonBase u v) : Cost (SmallSize.bound 7) u v := by
  obtain ⟨s,t,d,a,b,x,y,red,rfl,rfl⟩ := h
  exact (bases red.pair (red.parity c eq) x y).expand x.1.1 c.first.1 c.second.1

theorem common_base_iff (c : PairOn l r u v) (h : CommonBase u v) :
    I l r u = I l r v ↔ Cost (SmallSize.bound 7) u v ∧ Cost (SmallSize.bound 7) v u :=
  ⟨fun eq => ⟨common_base c eq h,common_base c.symm eq.symm h.symm⟩,
    fun go => go.1.interleaved c.first.1 c.stable c.stable' c.left⟩

end Qwe.Rauzy.Seven
