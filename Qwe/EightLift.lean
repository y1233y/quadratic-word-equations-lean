import Qwe.EightClear
import Qwe.EightResult
import Qwe.SevenRaise

/-! Lifting an exchange from eight names into the original diagram.
The new pair may be specified as two points before the choice of
names or a common table. -/
namespace Qwe.Rauzy.Seven
open Diagram Parity Promote EightPairs

variable {s t u w : State} {F G : Frame} {m n : Place} {i K : Nat}
    {x y : Point} {D : Expansion} {l r : Tag}

theorem Cuttable.witness (a : Cuttable s i) (v : Proper s) (c : Clear s) :
    ∃ t, Marked.Projects s t ∧ Marked.Q t ∧ Hidden s t i := by
  obtain ⟨u,pr,vu,bu,ns⟩ := a
  obtain ⟨w,p,q⟩ := bu.base
  have small := p.embedding vu q.1
  obtain ⟨t,j,k,perm⟩ := recover_Q v c q (small.trans (pr.embedding v vu))
  have miss := (List.nodup_cons.mp (ns.nodup v.1.1)).1
  exact ⟨t,j,k,ns.mem_iff.mpr List.mem_cons_self,fun m => miss (small.mem (perm.mem_iff.mp m))⟩

theorem AtPair.names (a : AtPair F x y t) (v : Proper s) (w : Proper t)
    (b : ClearBase t) (size : s.1.length = t.1.length) :
    ∃ u, Equivalent t u ∧ (Rauzy.names s.1).Perm (Rauzy.names u.1) ∧
      ClearBase u ∧ AtPair F x y u := by
  obtain ⟨m,i,z,d,cut,rfl,rfl⟩ := a
  obtain ⟨f,hf,sf,ns⟩ := Align.bijection w.1.1 v.1.1 (by simp [Rauzy.names,size])
  let h := fun _ : Nat => false
  have e : Equivalent t (rename f h t) := ⟨f,h,hf,sf,rfl⟩
  obtain ⟨n,dn,pin⟩ := Align.display d f h hf sf
  refine ⟨_,e,?_,(ClearBase.of_bare e.bare w b).2,
    ⟨n,f i,z,dn,cut.rename w (cut.other w) f h hf sf,?_,?_⟩⟩
  · simp only [rename,names_paint,ns]; exact .rfl
  · simp [pin,h]
  · simp [pin,h]

def candidateCost := exchangeCost + prepCost * 7

theorem swap_candidate {k : Nat} {p : Nat → Point} {f : EightPairs.Pair}
    (coord : Coordinates F 8 k p) (reg : Regular F) (lo : 2 ≤ k) (hi : k ≤ 8)
    (v : Proper s) (d : Displays F m s) (c : ClearBase s) (af : Candidate k f)
    (sl : Parity.Stable l) (sr : Parity.Stable r) (ns : Parity.Unique l r s) :
    ∃ t, Proper t ∧ ClearBase t ∧ (names s.1).Perm (names t.1) ∧
      AtPair F (p f.1) (p f.2) t ∧ Cost candidateCost s t ∧ Cost candidateCost t s := by
  obtain ⟨_,pr,q⟩ := c.base
  obtain ⟨e,ae,b⟩ := coord.admissible reg lo hi v d ns pr q c.clear
  obtain ⟨w,vw,h,go,back⟩ := coord.exchange reg lo hi ae.1 af.1 b v.1 v.2.1 sl sr ns
  obtain ⟨t,vt,bt,cut,u,z⟩ := coord.clear reg lo hi af h vw (go.unique sl sr ns)
  have forward := go.trans u
  have ret : Cost candidateCost t s := by rw [candidateCost,Nat.add_comm]; exact z.trans back
  have len : s.1.length = t.1.length := by
    obtain ⟨_,_,p,eq,_⟩ := forward
    exact p.length.trans eq.length
  obtain ⟨a,eq,perm,ca,ready⟩ := cut.names v vt bt len
  exact ⟨a,eq.proper vt,ca,perm,ready,forward.equiv (Equivalent.refl _) eq,
    ret.equiv eq (Equivalent.refl _)⟩

/-- A legal eight-name projection and a candidate in its actual
numbering. No path or lifting hypothesis occurs in this definition. -/
def Exposed (F : Frame) (x y : Point) (s : State) : Prop :=
  ∃ m t G k p f, Displays F m s ∧ Marked.Projects s t ∧ Proper t ∧ ClearBase t ∧
    Regular G ∧ Displays G m t ∧ F.root = G.root ∧ 2 ≤ k ∧ k ≤ 8 ∧
    Coordinates G 8 k p ∧ Candidate k f ∧ p f.1 = x ∧ p f.2 = y

/-- Both orientations denote the same unordered pair. -/
def EitherOrder (x y a b : Point) := x = a ∧ y = b ∨ x = b ∧ y = a

private theorem single (v : Proper t) (size : t.1.length = 8)
    (pr : Marked.Projects t w) (q : Marked.Q w) (h : Hidden t w i) (b : Bool) :
    ∀ x y, Hides t w n x y ↔ EitherOrder x y (n i b) (n i (!b)) := by
  have ns : (i :: names w.1).Perm (names t.1) := by
    refine Finite.perm_subset (List.nodup_cons.mpr ⟨h.2,q.1.1.1⟩) ?_ ?_
    · intro j hj
      rcases List.mem_cons.mp hj with rfl|a
      · exact h.1
      · exact (pr.embedding v q.1).mem a
    · simp [names,q.2.1,size]
  intro x y
  constructor
  · rintro ⟨j,c,hj,rfl,rfl⟩
    have eq := (List.mem_cons.mp (ns.mem_iff.mpr hj.1)).resolve_right hj.2
    subst j
    cases c <;> cases b <;> simp [EitherOrder]
  · rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩)
    · exact ⟨i,b,h,rfl,rfl⟩
    · exact ⟨i,!b,h,rfl,by rw [Bool.not_not]⟩

def swapCost := SmallSize.bound 8

/-- An exchange with the *exact* set of pairs it leaves hidden. No
renaming choices outside the eight selected variables are required. -/
theorem swap_projected {k : Nat} {p : Nat → Point} {f : EightPairs.Pair}
    (v : Proper s) (cl : Clear s) (ds : Displays F m s)
    (pr : Marked.Projects s t) (vt : Proper t) (bt : ClearBase t)
    (reg : Regular G) (dt : Displays G m t) (root : F.root = G.root)
    (lo : 2 ≤ k) (hi : k ≤ 8) (coord : Coordinates G 8 k p) (af : Candidate k f) :
    ∃ u o z, Proper u ∧ Clear u ∧ Displays F o u ∧ Marked.Projects u z ∧ Marked.Q z ∧
      (∀ x y, Hides u z o x y ↔ EitherOrder x y (p f.1) (p f.2) ∨ Hides s t m x y) ∧
      LiftBound swapCost s u ∧ LiftBound swapCost u s := by
  obtain ⟨_,D,_,_,model⟩ := pr
  obtain ⟨w,vw,bw,ns,⟨n,i,b,dw,cut,x,y⟩,a,back⟩ :=
    swap_candidate coord reg lo hi vt dt bt af slot_stable slot_stable model.unique_slots
  have pair : PairOn slotTag slotTag t w :=
    Shared.pair ⟨G,m,n,reg,dt,dw⟩ vt vw slot_stable slot_stable model.unique_slots
  have size : w.1.length = 8 := by
    have eq := coord.points.length_eq
    rw [Frame.points,List.length_map,List.length_map,List.length_range,←dw.top.length_eq,
      gaps_length] at eq
    omega
  have big : Proper (expandState D t) := by rw [model.exactRows]; exact v
  have endAt : Clear (expandState D t) := by rw [model.exactRows]; exact cl
  have old : Displays F m (expandState D t) := by rw [model.exactRows]; exact ds
  obtain ⟨u,cu,_,_⟩ := lift_cleared pair ns a back D big endAt bw
  obtain ⟨o,d,inside,outside⟩ := raise_pair dt dw old vw.1 u.1 root
  obtain ⟨z,r,q,hidden⟩ := cut.witness vw bw.clear
  obtain ⟨z',r',q',all⟩ :=
    (pair.reduction_any D ns).raise_hides r q u cu.clear inside outside
  have h := (LiftBound.small vt.1 (Nat.le_of_eq (pair.same_size.trans size)) a).expand vt.1 big.1 u.1
  have j := (LiftBound.small vw.1 (Nat.le_of_eq size) back).expand vw.1 u.1 big.1
  rw [model.exactRows] at h j all
  refine ⟨_,o,z',u,cu.clear,d,r',q',?_,h,j⟩
  intro a b'
  rw [all,single vw size r q hidden b,x,y]

theorem Exposed.arrange (h : Exposed F x y s) (v : Proper s) (cl : Clear s) :
    Arrange swapCost F x y s := by
  obtain ⟨m,t,G,k,p,f,d,pr,vt,bt,reg,dt,root,lo,hi,c,a,rfl,rfl⟩ := h
  obtain ⟨u,o,_,vu,cu,du,j,q,hidden,out,back⟩ :=
    swap_projected v cl d pr vt bt reg dt root lo hi c a
  obtain ⟨i,b,hid,eq,eq'⟩ := (hidden (p f.1) (p f.2)).mpr (.inl (.inl ⟨rfl,rfl⟩))
  exact ⟨u,vu,out,back,o,i,b,du,hid.cuttable vu cu j q,eq,eq'⟩

end Qwe.Rauzy.Seven
