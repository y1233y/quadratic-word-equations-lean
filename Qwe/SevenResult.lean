import Qwe.PaperSix
import Qwe.SevenInduction
import Qwe.ReversibleSix
import Qwe.RunLength
import Qwe.SevenOpen
import Qwe.SevenSlots

/-! Preparation and the seven-name case require no geometric assumptions.
The local premise used below is proved in SevenComplete. -/
namespace Qwe.Rauzy.Seven
open Parity

theorem six : Exchange6 := fun v n i a => PaperSix.trip v n i a

theorem prepare {s : State} (v : Proper s) (h : Marked.seven s) :
    ∃ t as bs, Path s as t ∧ Path t bs s ∧ Proper t ∧ Prepared t ∧
      runs as ≤ prepCost * s.1.length ∧ runs bs ≤ prepCost * s.1.length :=
  prepare_from_six six v h

/-- Check both size estimates on paths that restore the literal input. -/
theorem prepare_bounded {s : State} (v : Proper s) (h : Marked.seven s) :
    ∃ t as bs, Path s as t ∧ Path t bs s ∧ Proper t ∧ ClearBase t ∧
      runs as ≤ prepCost * s.1.length ∧ runs bs ≤ prepCost * s.1.length ∧
      as.length ≤ prepCost * s.1.length ^ 2 ∧ bs.length ≤ prepCost * s.1.length ^ 2 := by
  obtain ⟨t,_,_,p,q,vt,b,u,w⟩ := prepare v h
  obtain ⟨_,a,le,len⟩ := p.run_length v.1
  obtain ⟨_,z,le',len'⟩ := q.run_length vt.1
  rw [←p.length] at len'
  rw [Nat.pow_two,←Nat.mul_assoc]
  exact ⟨_,_,_,a,z,vt,b.base vt,Nat.le_trans le u,Nat.le_trans le' w,
    Nat.le_trans len (Nat.mul_le_mul_right _ u),Nat.le_trans len' (Nat.mul_le_mul_right _ w)⟩

theorem connect_of_deletion {K : Nat} (del : Deletion K) {l r : Tag} {s t : State}
    (c : PairOn l r s t) (eq : I l r s = I l r t) (x : Marked.seven s) (y : Marked.seven t) :
    Cost (scale K * s.1.length) s t ∧ Cost (scale K * s.1.length) t s := by
  refine ⟨link_of_exchanges six del c eq x y,?_⟩
  rw [c.same_size]
  exact link_of_exchanges six del c.symm eq.symm y x

/-- The linear run and quadratic move bounds for both directions.
The first argument is supplied by Seven.deletion in SevenComplete. -/
theorem bounds_of_deletion {K : Nat} (del : Deletion K) {l r : Tag} {s t : State}
    (c : PairOn l r s t) (x : Marked.seven s) (y : Marked.seven t) :
    I l r s = I l r t ↔
    ∃ as bs u v, Path s as u ∧ Equivalent u t ∧ Path t bs v ∧ Equivalent v s ∧
      runs as ≤ scale K * s.1.length ∧ runs bs ≤ scale K * s.1.length ∧
      as.length ≤ scale K * s.1.length ^ 2 ∧ bs.length ≤ scale K * s.1.length ^ 2 := by
  constructor
  · intro eq
    obtain ⟨a,b⟩ := connect_of_deletion del c eq x y
    obtain ⟨_,_,p,e,le,len⟩ := a.run_length c.first.1
    obtain ⟨_,_,q,f,le',len'⟩ := b.run_length c.second.1
    rw [←c.same_size] at len'
    rw [Nat.pow_two,←Nat.mul_assoc]
    exact ⟨_,_,_,_,p,e,q,f,le,le',len,len'⟩
  · rintro ⟨_,_,_,_,p,e,_,_,le,_⟩
    have a : Cost (scale K * s.1.length) s t := ⟨_,_,p,e,le⟩
    exact a.parity c.first.1 c.stable c.stable' c.left

end Qwe.Rauzy.Seven

namespace Qwe.Rauzy.Marked
variable {a b : Nat} {le : a ≤ b}

theorem connect_from_deletion {K : Nat} (order : a ≤ b) (del : Seven.Deletion K) :
    (geometry a b order).SameParity (Seven.scale K) := by
  intro root s t _ _ v w _ _ x y ns nt _ eq frame
  obtain ⟨F,m,n,r,len,d,e⟩ := frame
  have size : s.1.length = root.1.length := by
    have h := d.top.length_eq
    rw [Diagram.gaps_length] at h
    simp only [Diagram.Frame.points,List.length_map,←h] at len
    omega
  have c : Seven.PairOn tagIndex tagIndex s t :=
    ⟨v,w,index_stable,index_stable,ns,nt,⟨F,m,n,r,d,e⟩⟩
  rw [←size]
  exact (Seven.connect_of_deletion del c eq x y).1

theorem main_from_deletion {D K : Nat} (dm : DayManea D) (del : Seven.Deletion K)
    (reps : ∃ k, (geometry a b le).Representatives k)
    (first : (geometry a b le).ExcludeEntry) :
    (∃ C, Proposition11 C) ∧ (∃ L, CertificateBound L 15) :=
  main_large dm (le := le) ⟨⟨_,connect_from_deletion le del⟩,reps,first⟩

end Qwe.Rauzy.Marked
