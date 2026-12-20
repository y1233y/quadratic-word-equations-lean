import Qwe.SevenTreeStep

/-! Lemma 19(2) at μ = 6, with no size restriction. Every deletion
merges at most one pair of cycles. This bound and the retained
seven marks force the reduced rank parameter to be six again. -/
namespace Qwe.Rauzy.Seven
open Parity Promote Marked
variable {s t : State} {l r : Tag} {K : Nat}

theorem smaller_mu {u : State} {d : Expansion}
    (v : Proper s) (w : Proper u) (b : ClearBase u)
    (big : Proper (expandState d u)) (go : Cost K s (expandState d u))
    (six : mu s = 6) : mu u = 6 := by
  have high := marked_high w b.marked
  have low := Deletion.expand_mono w big
  rw [←invariant (.edge v big go),six] at low
  exact Nat.le_antisymm low high

private theorem shrink_bound {m n : Nat} (a : 7 ≤ m) (b : m < n) :
    treeCost + budget treeCost m + treeCost ≤ budget treeCost n := by
  have le := Nat.mul_le_mul_left (2*treeCost) (show m-7+1 ≤ n-7 by omega)
  rw [Nat.mul_succ] at le
  unfold budget
  omega

theorem contract_tree {s t : State} {l r : Tag} (c : PairOn l r s t)
    (eq : I l r s = I l r t) (a : ClearBase s) (b : ClearBase t) (six : mu s = 6) :
    Cost (budget treeCost s.1.length) s t := by
  by_cases large : 7 < s.1.length
  · obtain ⟨u,v,d,_,_,lt,cu,cv,red,vu,vv,left,right,back⟩ := delete_tree c a b six large
    have left := left.cost c.first.1
    have right := right.cost c.second.1
    have back := back.cost vv.1
    have same := red.parity (c.follow vu vv left right) (c.agree eq left right)
    have rank := smaller_mu c.first red.pair.first cu vu left six
    have small := contract_tree red.pair same cu cv rank
    have up := small.expand red.pair.first.1 vu.1 vv.1
    exact ((left.trans up).trans back).mono (shrink_bound (size_lower cu.marked) lt)
  have low := size_lower a.marked
  exact (on_seven c eq (by omega) a.marked b.marked).mono (Nat.le_add_right ..)
termination_by s.1.length

private theorem prep_estimate {n : Nat} (h : 1 ≤ n) :
    prepCost*n + budget treeCost n + prepCost*n ≤ scale treeCost * n := by
  rw [scale,Nat.add_mul,Nat.add_mul,Nat.add_mul]
  have a := Nat.le_mul_of_pos_right (SmallSize.bound 7) h
  have b := Nat.mul_le_mul_left (2*treeCost) (Nat.sub_le n 7)
  exact Nat.add_le_add (Nat.add_le_add (Nat.le_refl _) (Nat.add_le_add a b)) (Nat.le_refl _)

/-- All sizes, with the input marks in their original, possibly
uncleared, form. No exchange or deletion assumption. -/
theorem at_mu_six (c : PairOn l r s t) (eq : I l r s = I l r t)
    (a : Marked.seven s) (b : Marked.seven t) (six : mu s = 6) :
    Cost (scale treeCost * s.1.length) s t := by
  obtain ⟨u,_,_,p,_,vu,pu,le,_⟩ := prepare c.first a
  obtain ⟨v,_,_,q,ret,vv,pv,_,rb⟩ := prepare c.second b
  have left := (Cost.of_path p).mono le
  have right := Cost.of_path q
  have rank := (invariant (.edge c.first vu left)).symm.trans six
  have join := contract_tree (c.follow vu vv left right) (c.agree eq left right)
    (pu.base vu) (pv.base vv) rank
  rw [←p.length] at join
  rw [←c.same_size] at rb
  have lo := size_lower a
  exact ((left.trans join).trans ((Cost.of_path ret).mono rb)).mono (prep_estimate (by omega))

theorem at_mu_six_iff (c : PairOn l r s t) (a : Marked.seven s) (b : Marked.seven t)
    (six : mu s = 6) : I l r s = I l r t ↔
    Cost (scale treeCost * s.1.length) s t ∧ Cost (scale treeCost * s.1.length) t s := by
  refine ⟨fun eq => ⟨at_mu_six c eq a b six,?_⟩,
    fun h => h.1.parity c.first.1 c.stable c.stable' c.left⟩
  rw [c.same_size]
  exact at_mu_six c.symm eq.symm b a (c.mu_eq.symm.trans six)

theorem mu_six_bounds (c : PairOn l r s t) (a : Marked.seven s) (b : Marked.seven t)
    (six : mu s = 6) : I l r s = I l r t ↔
    ∃ as bs u v, Path s as u ∧ Equivalent u t ∧ Path t bs v ∧ Equivalent v s ∧
      runs as ≤ scale treeCost * s.1.length ∧ runs bs ≤ scale treeCost * s.1.length ∧
      as.length ≤ scale treeCost * s.1.length ^ 2 ∧ bs.length ≤ scale treeCost * s.1.length ^ 2 := by
  constructor
  · intro eq
    obtain ⟨go,back⟩ := (at_mu_six_iff c a b six).mp eq
    obtain ⟨_,_,p,e,le,len⟩ := go.run_length c.first.1
    obtain ⟨_,_,q,f,le',len'⟩ := back.run_length c.second.1
    rw [←c.same_size] at len'
    rw [Nat.pow_two,←Nat.mul_assoc]
    exact ⟨_,_,_,_,p,e,q,f,le,le',len,len'⟩
  · rintro ⟨_,_,_,_,p,e,_,_,le,_⟩
    have go : Cost (scale treeCost * s.1.length) s t := ⟨_,_,p,e,le⟩
    exact go.parity c.first.1 c.stable c.stable' c.left

end Qwe.Rauzy.Seven
