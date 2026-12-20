import Qwe.PaperSevenTails
import Qwe.PaperInterleave
import Qwe.SevenHighCase
import Qwe.SevenShortMerge

/-! Lemma 19(2) and Proposition 27. The choice depends only on
the original rooted frame and μ. The two exceptional configurations
are resolved by trying the ends of an original top edge. -/
namespace Qwe.Rauzy.Seven
open Diagram Parity Marked
variable {s t : State} {l r : Tag}

/-- §§9.3 and 9.5, when the root cycle already has at least six points. -/
theorem long_step {F : Frame} {m n : Place}
    (c : PairOn l r s t) (a : ClearBase s) (b : ClearBase t)
    (reg : Regular F) (ds : Displays F m s) (dt : Displays F n t)
    (long : LongRoot F) (high : 6 ≤ mu s) (large : 7 < s.1.length) :
    Smaller treeCost s t := by
  rcases Nat.eq_or_lt_of_le high with eq|gt
  · exact tree_step c reg ds dt a b eq.symm (c.mu_eq.symm.trans eq.symm) long large
  · exact (fix_long c.first ds reg a long gt).smaller
      (fix_long c.second dt reg b long (c.mu_eq ▸ gt)) c reg

/-- §9.4. The short-root merger and, unless finished, the next
long-root step are made on the same two diagrams. The value of μ
used for the second step is transported by the merger formula. -/
theorem common_deletion (c : PairOn l r s t) (a : ClearBase s) (b : ClearBase t)
    (large : 7 < s.1.length) : Progress treeCost s t := by
  obtain ⟨F,m,n,reg,ds,dt⟩ := c.shared
  have high := marked_high c.first a.marked
  by_cases long : LongRoot F
  · exact .single (long_step c a b reg ds dt long high large)
  have short : ShortRoot F := Classical.byContradiction long
  obtain ⟨y,hy,out,sz⟩ := Forest.outside_large c.first ds reg high short
  have gone := (fix_short c.first ds reg a short hy out).remove
      (fix_short c.second dt reg b short hy out) c reg
  obtain ⟨u,v,D,A,B,len,cu,cv,red,vu,vv,left,right,ret,G,p,q,i,x,z,cut,rg,du,dv,ord⟩ := gone
  obtain ⟨_,same,next⟩ := ShortMerge.parameters c.first ds reg red.pair.first du rg
    short hy out sz cut ord len vu left high
  by_cases more : 7 < u.1.length
  · have step := long_step red.pair cu cv rg du dv next (by rwa [same]) more
    exact .joined (by omega) cu cv red vu vv left right ret step
  exact .single ⟨_,_,_,_,_,by omega,cu,cv,red,vu,vv,left,right,ret⟩

/-- Discharge the local hypothesis of the seven-name induction. -/
theorem deletion : Deletion treeCost := fun c _ a b h => common_deletion c a b h

def runConstant := Tail.scale treeCost

/-- Use the same exchanges for the linear number of runs and the
quadratic number of ordinary moves. -/
theorem routes (c : PairOn l r s t) (eq : I l r s = I l r t)
    (a : Marked.seven s) (b : Marked.seven t) :
    LiftBound (runConstant * s.1.length) s t ∧ LiftBound (runConstant * s.1.length) t s := by
  refine ⟨Tail.link deletion c eq a b,?_⟩
  rw [c.same_size]
  exact Tail.link deletion c.symm eq.symm b a

/-- Lemma 19(2), using the input diagram itself. No hypothesis that
the two states are already in the same move component is needed. -/
theorem lemma19_2 (c : PairOn l r s t) (eq : I l r s = I l r t)
    (a : Marked.seven s) (b : Marked.seven t) :
    Cost (runConstant * s.1.length) s t ∧ Cost (runConstant * s.1.length) t s := by
  obtain ⟨p,q⟩ := routes c eq a b
  exact ⟨p.cost c.first.1,q.cost c.second.1⟩

/-- Proposition 27, including the converse and both move bounds.
The final renaming leaves every directed gap word unchanged. -/
theorem bounds (c : PairOn l r s t) (a : Marked.seven s) (b : Marked.seven t) :
    I l r s = I l r t ↔
    ∃ as bs u v, Path s as u ∧ Equivalent u t ∧ Path t bs v ∧ Equivalent v s ∧
      runs as ≤ runConstant * s.1.length ∧ runs bs ≤ runConstant * s.1.length ∧
      as.length ≤ runConstant * s.1.length ^ 2 ∧ bs.length ≤ runConstant * s.1.length ^ 2 := by
  constructor
  · intro eq
    obtain ⟨a,b⟩ := routes c eq a b
    obtain ⟨_,_,p,e,le,len⟩ := a.realise c.first.1
    obtain ⟨_,_,q,f,le',len'⟩ := b.realise c.second.1
    rw [←c.same_size] at len'
    rw [Nat.pow_two,←Nat.mul_assoc]
    exact ⟨_,_,_,_,p,e,q,f,le,le',len,len'⟩
  · rintro ⟨_,_,_,_,p,e,_,_,le,_⟩
    have a : Cost (runConstant * s.1.length) s t := ⟨_,_,p,e,le⟩
    exact a.interleaved c.first.1 c.stable c.stable' c.left

end Qwe.Rauzy.Seven

namespace Qwe.Rauzy.Marked
variable {a b : Nat} {le : a ≤ b}

/-- Application to the geometric interface used for Proposition 11. -/
theorem same_parity (order : a ≤ b) :
    (geometry a b order).SameParity Seven.runConstant := by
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
  exact (Seven.lemma19_2 c eq x y).1

/-- Lemma 19 is no longer an assumption. The remaining assumptions
are the positive-move result, the representatives and the exclusion. -/
theorem main_after_19 {D : Nat} (dm : DayManea D)
    (reps : ∃ k, (geometry a b le).Representatives k)
    (first : (geometry a b le).ExcludeEntry) :
    (∃ C, Proposition11 C) ∧ (∃ L, CertificateBound L 15) :=
  main_large dm (le := le) ⟨⟨_,same_parity le⟩,reps,first⟩

end Qwe.Rauzy.Marked
