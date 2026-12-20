import Qwe.SevenMoveRoot
import Qwe.SevenRootClear
import Qwe.SevenSix

/-! The high-rank case of Lemma 19(2). The choice depends only on
the original rooted frame and μ. The two exceptional configurations
are resolved by trying the ends of an original top edge. -/
namespace Qwe.Rauzy.Seven
open Diagram Parity Marked
variable {s t : State} {l r : Tag} {F : Frame} {m : Place}

theorem ReadyRoot.cut (a : ReadyRoot F s) (v : Proper s) (reg : Regular F)
    (long : LongRoot F) (high : 6 < mu s) : AtPair F (T F F.root) (third F) s := by
  obtain ⟨G,n,t,rg,d,e,root,w,emb,mx,mq,i,b,o,x,y,u,pu,vu,ns,cu,twist⟩ := a
  obtain ⟨z,pz,vz,perm,cz,fz⟩ := root_clear v d reg emb w e rg root x y o pu vu ns cu twist mx mq long
  have large := root_rank reg d v long pz vz perm x y high
  have base : ClearBase z := ⟨cz,fz.project vz large cz⟩
  exact ⟨n,i,b,d,⟨z,pz,vz,base,perm⟩,x,y⟩

private theorem cap7 : SmallSize.bound 7 ≤ swapCost := by
  exact SmallSize.bound_mono (by decide : 7 ≤ 8)

theorem fix_long (v : Proper s) (d : Displays F m s) (reg : Regular F)
    (b : ClearBase s) (long : LongRoot F) (high : 6 < mu s) :
    Arrange treeCost F (T F F.root) (third F) s := by
  obtain ⟨_,pr,q⟩ := b.base
  obtain ⟨u,_,_,vu,du,cu,pu,qu,one,a,a'⟩ :=
    either_end v d reg b.clear pr q (x := second F) (y := third F) rfl
  obtain ⟨w,_,_,vw,dw,cw,pw,qw,⟨rx,ry⟩,h,h'⟩ := both_ends vu du reg cu pu qu long one
  obtain ⟨z,vz,ready,g,g'⟩ := move_root vw dw reg cw pw qw long rx ry
  have go := (a.trans h).trans (g.mono cap7)
  have back := ((g'.mono cap7).trans h').trans a'
  have rank : 6 < mu z := by rw [←invariant (.edge v vz (go.cost v.1))]; exact high
  exact ⟨z,vz,go,back,ready.cut vz reg long rank⟩

/-- In both high-rank cases the prescribed pair is independent of
the two choices of the initial projection and of their parities. -/
theorem delete_high (c : PairOn l r s t) (a : ClearBase s) (b : ClearBase t)
    (high : 6 < mu s) : Smaller treeCost s t := by
  obtain ⟨F,m,n,reg,ds,dt⟩ := c.shared
  by_cases long : LongRoot F
  · have high' : 6 < mu t := by rw [←c.mu_eq]; exact high
    exact (fix_long c.first ds reg a long high).smaller
      (fix_long c.second dt reg b long high') c reg
  have h : ShortRoot F := Classical.byContradiction long
  obtain ⟨y,hy,out,_⟩ := Forest.outside_large c.first ds reg (Nat.le_of_lt high) h
  exact (fix_short c.first ds reg a h hy out).smaller
    (fix_short c.second dt reg b h hy out) c reg

end Qwe.Rauzy.Seven
