import Qwe.SevenFusePair
import Qwe.SevenHidden
import Qwe.SevenResult

/-! §9. Common deletion on a fixed labelled frame. The endpoints are
points of the frame, with no advance agreement on names or signs. -/
namespace Qwe.Rauzy.Seven
open Diagram Parity
variable {F : Frame} {s t u : State} {m : Place} {i K : Nat} {x y : Point} {l r : Tag}

def AtPair (F : Frame) (x y : Point) (s : State) : Prop :=
  ∃ m i b, Displays F m s ∧ Cuttable s i ∧ m i b = x ∧ m i (!b) = y

def Arrange (K : Nat) (F : Frame) (x y : Point) (s : State) : Prop :=
  ∃ u, Proper u ∧ LiftBound K s u ∧ LiftBound K u s ∧ AtPair F x y u

theorem AtPair.flip (a : AtPair F x y s) : AtPair F y x s := by
  obtain ⟨m,i,b,d,c,rfl,rfl⟩ := a
  exact ⟨m,i,!b,d,c,rfl,by rw [Bool.not_not]⟩

theorem Hidden.cuttable (a : Hidden s t i) (v : Proper s) (c : Promote.Clear s)
    (p : Marked.Projects s t) (q : Marked.Q t) : Cuttable s i := by
  obtain ⟨_,pr,w,b,perm,_⟩ := remove_hidden v c p q a.1 a.2
  exact ⟨_,pr,w,b,perm⟩

theorem Hidden.atPair (a : Hidden s t i) (v : Proper s) (c : Promote.Clear s)
    (p : Marked.Projects s t) (q : Marked.Q t) (d : Displays F m s) (z : Bool) :
    AtPair F (m i z) (m i (!z)) s :=
  ⟨_,_,_,d,a.cuttable v c p q,rfl,rfl⟩

theorem AtPair.arrange (a : AtPair F x y s) (v : Proper s) : Arrange K F x y s :=
  ⟨s,v,(LiftBound.zero (Equivalent.refl s)).mono (Nat.zero_le _),
    (LiftBound.zero (Equivalent.refl s)).mono (Nat.zero_le _),a⟩

/-- The new common display, retaining the splices in both matchings.
This permits the next round to start on the actual merged cycle. -/
def Removed (K : Nat) (F : Frame) (x y : Point) (s t : State) : Prop :=
  ∃ u v D a b, u.1.length + 1 = s.1.length ∧ ClearBase u ∧ ClearBase v ∧
    Reduction D a b u v ∧ Proper (expandState D u) ∧ Proper (expandState D v) ∧
    LiftBound K s (expandState D u) ∧ LiftBound K t (expandState D v) ∧ LiftBound K (expandState D v) t ∧
    ∃ G m n i z w, Fuse.Cut F z w i G D ∧ Regular G ∧ Displays G m u ∧ Displays G n v ∧
      ((z = x ∧ w = y) ∨ (z = y ∧ w = x))

theorem Removed.smaller (p : Removed K F x y s t) : Smaller K s t := by
  obtain ⟨_,_,_,_,_,len,cu,cv,red,vu,vv,p,q,r,_⟩ := p
  exact ⟨_,_,_,_,_,by omega,cu,cv,red,vu,vv,p,q,r⟩

/-- No move or parity assumption is needed for the common deletion. -/
theorem AtPair.remove (a : AtPair F x y s) (b : AtPair F x y t)
    (c : PairOn l r s t) (reg : Regular F) : Removed 0 F x y s t := by
  obtain ⟨m,i,g,ds,cs,e,f⟩ := a
  obtain ⟨n,j,h,dt,ct,l₁,l₂⟩ := b
  have pin : ∃ z, n j z = m i false ∧ n j (!z) = m i true := by
    cases g
    · exact ⟨h,l₁.trans e.symm,l₂.trans f.symm⟩
    · exact ⟨!h,l₂.trans f.symm,by rw [Bool.not_not]; exact l₁.trans e.symm⟩
  obtain ⟨_,a,b⟩ := pin
  obtain ⟨w,o,eq,perm,dw,pin',_,cut⟩ := align_cuttable c.first c.second cs ct ds dt a b
  have vw := eq.proper c.second
  have both := c.follow c.first vw (Equivalent.refl s).cost eq.cost
  obtain ⟨u,v,D,sz,cu,cv,red,eu,ev,G,splice,regular,du,dv⟩ := Fuse.same_pair both reg ds dw cs cut perm pin'
  refine ⟨u,v,D,_,_,sz,cu,cv,red,?_⟩
  rw [eu,ev]
  refine ⟨c.first,vw,LiftBound.zero (Equivalent.refl s),LiftBound.zero eq,LiftBound.zero eq.symm,
    G,m,o,i,_,_,splice,regular,du,dv,?_⟩
  cases g
  · exact .inl ⟨e,f⟩
  · exact .inr ⟨f,e⟩

theorem AtPair.smaller (a : AtPair F x y s) (b : AtPair F x y t)
    (c : PairOn l r s t) (reg : Regular F) : Smaller 0 s t :=
  (a.remove b c reg).smaller

theorem Arrange.remove (a : Arrange K F x y s) (b : Arrange K F x y t)
    (c : PairOn l r s t) (reg : Regular F) : Removed K F x y s t := by
  obtain ⟨w,vw,p,_,aw⟩ := a
  obtain ⟨z,vz,q,back,az⟩ := b
  obtain ⟨u,v,D,A,B,lt,cu,cv,red,vu,vv,left,right,ret,cut⟩ :=
    aw.remove az (c.follow vw vz (p.cost c.first.1) (q.cost c.second.1)) reg
  have len : s.1.length = w.1.length := by
    obtain ⟨_,_,h,e,_⟩ := p.cost c.first.1
    exact h.length.trans e.length
  exact ⟨u,v,D,A,B,by omega,cu,cv,red,vu,vv,by simpa using p.trans left,
    by simpa using q.trans right,by simpa using ret.trans back,cut⟩

theorem Arrange.smaller (a : Arrange K F x y s) (b : Arrange K F x y t)
    (c : PairOn l r s t) (reg : Regular F) : Smaller K s t :=
  (a.remove b c reg).smaller

/-- At eight names the common pair leaves exactly seven marks.
Use the seven-name theorem once and restore the very same words. -/
theorem Smaller.eight (h : Smaller K s t) (c : PairOn l r s t)
    (n : s.1.length = 8) (eq : I l r s = I l r t) :
    Cost (K + SmallSize.bound 7 + K) s t := by
  obtain ⟨u,v,D,A,B,lt,cu,cv,red,vu,vv,left,right,ret⟩ := h
  have left := left.cost c.first.1
  have right := right.cost c.second.1
  have ret := ret.cost vv.1
  have agree := red.parity (c.follow vu vv left right) (c.agree eq left right)
  have low := size_lower cu.marked
  have p := on_seven red.pair agree (by omega) cu.marked cv.marked
  exact (left.trans (p.expand red.pair.first.1 vu.1 vv.1)).trans ret

theorem AtPair.eight (a : AtPair F x y s) (b : AtPair F x y t)
    (c : PairOn l r s t) (reg : Regular F) (n : s.1.length = 8) (eq : I l r s = I l r t) :
    Cost (SmallSize.bound 7) s t := by
  simpa using (a.smaller b c reg).eight c n eq

theorem AtPair.eight_iff (a : AtPair F x y s) (b : AtPair F x y t)
    (c : PairOn l r s t) (reg : Regular F) (n : s.1.length = 8) :
    I l r s = I l r t ↔ Cost (SmallSize.bound 7) s t ∧ Cost (SmallSize.bound 7) t s :=
  ⟨fun eq => ⟨a.eight b c reg n eq,b.eight a c.symm reg (c.same_size.symm.trans n) eq.symm⟩,
    fun h => h.1.interleaved c.first.1 c.stable c.stable' c.left⟩

end Qwe.Rauzy.Seven
