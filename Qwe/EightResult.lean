import Qwe.EightPath
import Qwe.EightAdmit
import Qwe.EightRestore
import Qwe.SevenCoordinates

/-! Lemma 19(2) for arbitrary eight-name inputs on the given points.
There is no numbering, clear-tail or exchange hypothesis in on_eight_iff. -/
namespace Qwe.Rauzy.EightPairs
open Seven Parity Diagram
variable {F : Frame} {m : Place} {s t : State} {l r : Tag}

theorem enumerate_eight (reg : Regular F) (d : Displays F m s) (v : Proper s)
    (u : Parity.Unique l r s) (b : ClearBase s) (size : s.1.length = 8) :
    ∃ k p, 2 ≤ k ∧ k ≤ 8 ∧ Coordinates F 8 k p := by
  obtain ⟨t,pr,q⟩ := b.base
  obtain ⟨i,h⟩ := hidden_exists v q (by omega)
  have perm : (names s.1).Perm (i :: names t.1) := by
    apply List.Perm.symm
    refine Finite.perm_subset (List.nodup_cons.mpr ⟨h.2,q.1.1.1⟩) ?_ ?_
    · intro j hj
      rcases List.mem_cons.mp hj with rfl|m
      · exact h.1
      · exact (pr.embedding v q.1).mem m
    · simp [names,q.2.1,size]
  obtain ⟨w,G,D,cut,dw,_,_,blanked,_⟩ := Fuse.project v d u (h.other v pr q.1)
  have qw := q.of_erase v.1 pr perm blanked
  exact enumerate_cut cut reg d dw qw (h.avoid v pr q.1 d reg b.clear false)
    (h.avoid v pr q.1 d reg b.clear true)

theorem cleared (c : PairOn l r s t) (size : s.1.length = 8)
    (a : ClearBase s) (b : ClearBase t) :
    I l r s = I l r t ↔ Cost joinCost s t ∧ Cost joinCost t s := by
  obtain ⟨F,m,n,r,ds,dt⟩ := c.shared
  obtain ⟨k,p,lo,hi,coord⟩ := enumerate_eight r ds c.first c.left a size
  obtain ⟨_,ps,qs⟩ := a.base
  obtain ⟨_,pt,qt⟩ := b.base
  obtain ⟨e,ae,es⟩ := coord.admissible r lo hi c.first ds c.left ps qs a.clear
  obtain ⟨f,af,ft⟩ := coord.admissible r lo hi c.second dt c.right pt qt b.clear
  exact coord.iff r lo hi ae.1 af.1 es ft c

end Qwe.Rauzy.EightPairs

namespace Qwe.Rauzy.Seven
open Parity Diagram
variable {s t : State} {l r : Tag} {K : Nat}

def eightCost := prepCost * 8 + EightPairs.joinCost + prepCost * 8

theorem on_eight (c : PairOn l r s t) (eq : I l r s = I l r t)
    (n : s.1.length = 8) (x : Marked.seven s) (y : Marked.seven t) : Cost eightCost s t := by
  obtain ⟨u,_,_,p,_,vu,pu,a,_⟩ := prepare c.first x
  obtain ⟨v,_,_,q,ret,vv,pv,_,b⟩ := prepare c.second y
  rw [n] at a
  rw [←c.same_size,n] at b
  have left := (Cost.of_path p).mono a
  have right := Cost.of_path q
  have joined := (EightPairs.cleared (c.follow vu vv left right)
    (p.length.symm.trans n) (pu.base vu) (pv.base vv)).mp (c.agree eq left right)
  exact (left.trans joined.1).trans ((Cost.of_path ret).mono b)

theorem on_eight_iff (c : PairOn l r s t) (n : s.1.length = 8)
    (x : Marked.seven s) (y : Marked.seven t) :
    I l r s = I l r t ↔ Cost eightCost s t ∧ Cost eightCost t s :=
  ⟨fun eq => ⟨on_eight c eq n x y,on_eight c.symm eq.symm (c.same_size.symm.trans n) y x⟩,
    fun h => h.1.interleaved c.first.1 c.stable c.stable' c.left⟩

theorem eight_bounds (c : PairOn l r s t) (n : s.1.length = 8)
    (x : Marked.seven s) (y : Marked.seven t) :
    I l r s = I l r t ↔
    ∃ as bs u v, Path s as u ∧ Equivalent u t ∧ Path t bs v ∧ Equivalent v s ∧
      runs as ≤ eightCost ∧ runs bs ≤ eightCost ∧
      as.length ≤ eightCost * 8 ∧ bs.length ≤ eightCost * 8 := by
  constructor
  · intro eq
    obtain ⟨a,b⟩ := (on_eight_iff c n x y).mp eq
    obtain ⟨_,_,p,e,le,len⟩ := a.run_length c.first.1
    obtain ⟨_,_,q,f,le',len'⟩ := b.run_length c.second.1
    rw [n] at len
    rw [←c.same_size,n] at len'
    exact ⟨_,_,_,_,p,e,q,f,le,le',len,len'⟩
  · rintro ⟨_,_,_,_,p,e,_,_,le,_⟩
    have a : Cost eightCost s t := ⟨_,_,p,e,le⟩
    exact a.interleaved c.first.1 c.stable c.stable' c.left

end Qwe.Rauzy.Seven
