import Qwe.SevenStrip
import Qwe.SevenUnique
import Qwe.SevenSwitch

/-! Exchanges through eight variables. After a temporary exchange a
root neighbor may be hidden, so the incidence condition only requires
that deleting the indicated variable leaves a member of Q. -/
namespace Qwe.Rauzy.Seven
open Diagram Parity Select
variable {F : Frame} {s t u : State} {l r : Tag} {x y : Point} {m : Place} {i : Nat}

def eraseOne (s : State) (i : Nat) := restrictTo (fun a => a != i) s

def Port (F : Frame) (x y : Point) (s : State) : Prop :=
  ∃ m i b, Displays F m s ∧ Other s i ∧ Marked.Q (eraseOne s i) ∧
    m i b = x ∧ m i (!b) = y

theorem Port.flip (a : Port F x y s) : Port F y x s := by
  obtain ⟨m,i,b,d,o,q,rfl,rfl⟩ := a
  exact ⟨m,i,!b,d,o,q,rfl,by rw [Bool.not_not]⟩

theorem port_of_projection (d : Displays F m s) (v : Proper s) (p : Marked.Projects s t)
    (q : Marked.Q t) (perm : (names s.1).Perm (i :: names t.1)) (b : Bool) :
    Port F (m i b) (m i (!b)) s := by
  have h : Hidden s t i :=
    ⟨perm.mem_iff.mpr List.mem_cons_self,(List.nodup_cons.mp (perm.nodup v.1.1)).1⟩
  exact ⟨m,i,b,d,h.other v p q.1,q.of_erase v.1 p perm rfl,rfl,rfl⟩

private theorem project_port (v : Proper s) (d : Displays F m s) (a : Parity.Unique l r s)
    (o : Other s i) (q : Marked.Q (eraseOne s i)) :
    ∃ t G D, Fuse.Cut F (m i false) (m i true) i G D ∧ Displays G m t ∧
      Parity.Unique (Fuse.tag l) (Fuse.tag r) t ∧ (names s.1).Perm (i :: names t.1) ∧
      Marked.Q t ∧ expandState D t = s := by
  obtain ⟨t,G,D,h,e,ns,perm,b,eq⟩ := Fuse.project v d a o
  exact ⟨t,G,D,h,e,ns,perm,q.of_blank b,eq⟩

theorem Port.common (a : Port F x y s) (b : Port F x y t)
    (c : PairOn l r s t) (reg : Regular F) :
    ∃ w, Equivalent t w ∧ CommonBase s w := by
  obtain ⟨m,i,g,ds,os,qs,e,h₂⟩ := a
  obtain ⟨n,j,h,dt,ot,qt,l₁,l₂⟩ := b
  have pin : ∃ z, n j z = m i false ∧ n j (!z) = m i true := by
    cases g
    · exact ⟨h,l₁.trans e.symm,l₂.trans h₂.symm⟩
    · exact ⟨!h,l₂.trans h₂.symm,by rw [Bool.not_not]; exact l₁.trans e.symm⟩
  obtain ⟨z,n₀,n₁⟩ := pin
  obtain ⟨f,hf,sf,rfl,perm⟩ := Align.match_names c.first c.second c.same_size os.1 ot.1
  let d := fun _ : Nat => z
  let w := rename f d t
  have eq : Equivalent t w := ⟨f,d,hf,sf,rfl⟩
  obtain ⟨o,dw,atPin⟩ := Align.display dt f d hf sf
  have ow := Align.nonhead c.second ot f d hf
  have qw : Marked.Q (eraseOne w (f j)) := by
    have e : Equivalent (eraseOne t j) (eraseOne w (f j)) :=
      ⟨f,d,hf,sf,Align.restrict_rename j t f d hf⟩
    exact qt.of_bare e.bare
  have vw := eq.proper c.second
  have both := c.follow c.first vw (Equivalent.refl s).cost eq.cost
  obtain ⟨u,G,D,p,du,nu,pu,qu,eu⟩ := project_port c.first ds c.left os qs
  obtain ⟨v,H,E,cv,dv,nv,pv,qv,ev⟩ := project_port vw dw both.right ow qw
  have a₀ : o (f j) false = m (f j) false := by simpa [d,n₀] using atPin j false
  have a₁ : o (f j) true = m (f j) true := by simpa [d,n₁] using atPin j true
  rw [a₀,a₁] at cv
  obtain ⟨rfl,dv'⟩ := p.transport cv reg dv
  have pair : PairOn (Fuse.tag l) (Fuse.tag r) u v :=
    ⟨qu.1,qv.1,Fuse.stable c.stable,Fuse.stable c.stable',nu,nv,⟨_,_,_,p.regular reg,du,dv'⟩⟩
  have ns : (names s.1).Perm (names w.1) := by simpa only [w,rename,names_paint] using perm
  exact ⟨w,eq,u,v,D,_,_,qu,qv,pair.reduction_any D (pu.symm.trans (ns.trans pv)).cons_inv,eu,ev⟩

theorem Port.connect (a : Port F x y s) (b : Port F x y t)
    (c : PairOn l r s t) (reg : Regular F) (eq : I l r s = I l r t) :
    Cost (SmallSize.bound 7) s t := by
  obtain ⟨w,e,h⟩ := a.common b c reg
  have zero := (Equivalent.refl s).cost
  have full := c.follow c.first (e.proper c.second) zero e.cost
  exact (common_base full (c.agree eq zero e.cost) h).equiv (Equivalent.refl _) e.symm

theorem Port.iff (a : Port F x y s) (b : Port F x y t)
    (c : PairOn l r s t) (reg : Regular F) :
    I l r s = I l r t ↔ Cost (SmallSize.bound 7) s t ∧ Cost (SmallSize.bound 7) t s :=
  ⟨fun eq => ⟨a.connect b c reg eq,b.connect a c.symm reg eq.symm⟩,
    fun h => h.1.interleaved c.first.1 c.stable c.stable' c.left⟩

end Qwe.Rauzy.Seven
