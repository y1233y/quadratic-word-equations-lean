import Qwe.PaperSevenArm
import Qwe.SevenCoordinates

/-! §8.2, the eight-name step. The first projection keeps one name
from a tail. The new deleted pair avoids both root neighbours. -/
namespace Qwe.Rauzy.Seven.Tail
open Select Promote Parity EightPairs

variable {s t : State} {i : Nat}

/-- With one cycle choose two even points. With two cycles keep
one point from each. In both cases avoid the root and its neighbours. -/
theorem choose_pair {k : Nat} (lo : 2 ≤ k) (hi : k ≤ 8) :
    ∃ f, Candidate k f := by
  by_cases one : k = 8
  · subst k
    exact ⟨(2,4),by decide⟩
  refine ⟨(2,2*k),?_⟩
  simp only [Candidate,Admissible,Avoid,Ne,Prod.mk.injEq,ite_eq_right one]
  omega

def price := SmallSize.bound 8
def exchangeRuns := exchangeCost + prepCost * 7

theorem exchange (v : Proper s) (uniq : Parity.Unique slotTag slotTag s)
    (pr : Marked.Projects s t) (q : Marked.Q t)
    (perm : (names s.1).Perm (i :: names t.1)) (arm : Arm s i) :
    ∃ w, Proper w ∧ ClearBase w ∧ Cost exchangeRuns s w ∧ Cost exchangeRuns w s := by
  obtain ⟨reg,_,m,d⟩ := Marked.frame_ok v.1 v.2.1
  obtain ⟨a,G,D,cut,da,_,_,blank,_⟩ := Fuse.project v d uniq arm.1
  have qa := q.of_erase v.1 pr perm blank
  obtain ⟨k,p,lo,hi,c,e,ae,ord⟩ :=
    enumerate_cut_arm cut reg d da qa (safe v d reg pr q perm arm)
  have port := port_of_projection d v pr q perm false
  have first : Has (Marked.frame s) p e s := by
    unfold Has
    rcases ord with ⟨x,y⟩ | ⟨x,y⟩
    · rw [x,y]; exact port
    · rw [x,y]; exact port.flip
  obtain ⟨f,af⟩ := choose_pair lo hi
  obtain ⟨u,vu,h,go,back⟩ := c.exchange reg lo hi ae af.1 first v.1 v.2.1 slot_stable slot_stable uniq
  obtain ⟨w,vw,bw,_,a,b⟩ := c.clear reg lo hi af h vu (go.unique slot_stable slot_stable uniq)
  exact ⟨w,vw,bw,go.trans a,by rw [exchangeRuns,Nat.add_comm]; exact b.trans back⟩

/-- Lift the chosen eight-name exchange, including its return.
Only the expansions of the final edges can remain in the tails. -/
theorem decrease (v : Proper s) (core : Core s) (n : ¬ Clear s) :
    ∃ w, Proper w ∧ Core w ∧ tails w < tails s ∧ LiftBound price s w ∧ LiftBound price w s := by
  obtain ⟨u,r,e,⟨_,d,_,_,model⟩,vu,size,nz,p,q,perm,arm⟩ := project v core n
  obtain ⟨_,vw,bw,⟨_,t,path,eq,_⟩,back⟩ := exchange vu model.unique_slots p q perm arm
  obtain ⟨vt,bt⟩ := ClearBase.of_bare eq.symm.bare vw bw
  have ret := back.equiv eq.symm (Equivalent.refl _)
  have big : Valid (expandState d u) := by rw [model.exactRows]; exact v.1
  obtain ⟨_,walk,_,_,_⟩ := model.lift v.1 path
  have valid := walk.valid v.1
  have up := (LiftBound.small vu.1 (Nat.le_of_eq size) (Cost.of_path path)).expand vu.1 big valid
  have down := (LiftBound.small vt.1 (Nat.le_of_eq (path.length.symm.trans size)) ret).expand vt.1 valid big
  rw [model.exactRows] at up down
  have ir := path.expand_irred vu.1 big (by rw [model.exactRows]; exact v.2.2) vt.2.2
  have dec := tails_lift vu big path bt.clear
  rw [model.exactRows] at dec
  obtain ⟨z,pr,qz⟩ := bt.base
  have emb := pr.embedding vt qz.1
  have lifted : Core (expandState d t) :=
    ⟨z,qz,emb.pull_clear qz.1 bt.clear,emb.trans (Emb.expand vt valid)⟩
  exact ⟨_,⟨valid,walk.distinct v.2.1,ir⟩,lifted,by omega,up,down⟩

end Qwe.Rauzy.Seven.Tail
