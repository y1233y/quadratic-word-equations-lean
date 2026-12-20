import Qwe.SevenKeep

/-! §9. If the deleted pairs already agree as unordered pairs of
points, no changes of the base are necessary, at any size.  Recover
the entire list of lifts from these pairs and the directed words. -/
namespace Qwe.Rauzy.Seven
open Parity Diagram Promote
variable {s t u v w z : State} {F G : Frame} {m n : Place} {i : Nat}
  {l r : Tag} {D : Expansion}

/-- The record of hidden pairs is independent of the names of the
seven retained variables, and of the sign convention for every pair. -/
def Together (s t : State) : Prop :=
  ∃ F m n u v, Regular F ∧ Displays F m s ∧ Displays F n t ∧
    Clear s ∧ Clear t ∧ Marked.Projects s u ∧ Marked.Q u ∧ Marked.Projects t v ∧
    Marked.Q v ∧ ∀ x y, Hides s u m x y ↔ Hides t v n x y

theorem Together.symm (h : Together s t) : Together t s := by
  obtain ⟨F,m,n,u,v,r,a,b,cs,ct,p,q,j,k,h⟩ := h
  exact ⟨F,n,m,v,u,r,b,a,ct,cs,j,k,p,q,fun x y => (h x y).symm⟩

theorem hidden_exists (v : Proper s) (q : Marked.Q u) (size : 7 < s.1.length) :
    ∃ i, Hidden s u i := by
  apply Classical.byContradiction
  intro h
  have sub : names s.1 ⊆ names u.1 :=
    fun i hi => Classical.byContradiction fun miss => h ⟨i,hi,miss⟩
  have le := v.1.1.length_le_of_subset sub
  simp [names,q.2.1] at le
  omega

/-- Cutting one hidden pair removes precisely its two points from
the hidden matching. No choices of labels in the new projection
affect any of the other pairs. -/
theorem peel (vs : Proper s) (reg : Regular F) (d : Displays F m s)
    (p : Marked.Projects s u) (q : Marked.Q u) (h : Hidden s u i)
    (perm : (names s.1).Perm (i :: names w.1)) (vw : Proper w) (cw : Clear w)
    (eq : expandState D w = s) :
    ∃ z, Marked.Projects w z ∧ Marked.Q z ∧ ∀ x y,
      Hides w z m x y ↔ Hides s u m x y ∧ x ≠ m i false ∧ x ≠ m i true := by
  have small : names u.1 ⊆ names w.1 := by
    intro j hj
    have mem : j ∈ names s.1 := (p.embedding vs q.1).mem hj
    exact (List.mem_cons.mp (perm.mem_iff.mp mem)).resolve_left
      (fun e => h.2 (e ▸ hj))
  have a : Emb w s id := eq ▸ Emb.expand vw (show Valid (expandState D w) by rw [eq]; exact vs.1)
  obtain ⟨z,r,b,ns⟩ := recover_Q vw cw q ((p.embedding vs q.1).factor a small)
  have miss := (List.nodup_cons.mp (perm.nodup vs.1.1)).1
  refine ⟨z,r,b,fun x y => ⟨?_,?_⟩⟩
  · rintro ⟨j,f,hj,rfl,rfl⟩
    have mem : j ∈ names s.1 := a.mem hj.1
    have ne (g : Bool) : m j f ≠ m i g := fun e =>
      miss ((h.pin_inj vs p q.1 d reg mem e.symm).1.symm ▸ hj.1)
    exact ⟨⟨j,f,⟨mem,fun hit => hj.2 (ns.mem_iff.mpr hit)⟩,rfl,rfl⟩,ne _,ne _⟩
  · rintro ⟨⟨j,f,hj,rfl,rfl⟩,n₀,n₁⟩
    have ne : j ≠ i := by
      rintro rfl
      cases f
      · exact n₀ rfl
      · exact n₁ rfl
    exact ⟨j,f,⟨(List.mem_cons.mp (perm.mem_iff.mp hj.1)).resolve_left ne,
      fun hit => hj.2 (ns.mem_iff.mp hit)⟩,rfl,rfl⟩

theorem Together.step (h : Together s t) (c : PairOn l r s t)
    (size : 7 < s.1.length) :
    ∃ w z D, w.1.length + 1 = s.1.length ∧ Together w z ∧
      Reduction D (Fuse.tag l) (Fuse.tag r) w z ∧
      expandState D w = s ∧ Equivalent t (expandState D z) := by
  obtain ⟨F,m,n,u,v,reg,ds,dt,cs,ct,p,q,j,k,matchAll⟩ := h
  obtain ⟨i,hi⟩ := hidden_exists c.first q size
  obtain ⟨f,e,hf,x,y⟩ := (matchAll (m i false) (m i true)).mp ⟨i,false,hi,rfl,rfl⟩
  obtain ⟨t',o,v',eq,perm,dt',pin,j',k',hi',keep⟩ :=
    align_Q c.first c.second c.same_size (hi.other c.first p q.1)
      (hf.other c.second j k.1) ds dt x y j k hf
  have vt := eq.proper c.second
  have both := c.follow c.first vt (Equivalent.refl s).cost eq.cost
  have ct' := (ClearBase.of_bare eq.bare c.second ⟨ct,_,j,k⟩).2.clear
  obtain ⟨w,G,D,up,dw,uw,pw,vw,cw,ew⟩ :=
    Fuse.project_clear c.first ds c.left (hi.cuttable c.first cs p q)
  obtain ⟨z,H,E,dn,dz,uz,pz,vz,cz,ez⟩ :=
    Fuse.project_clear vt dt' both.right (hi'.cuttable vt ct' j' k')
  rw [pin] at dn
  obtain ⟨rfl,dz'⟩ := up.transport dn reg dz
  have pair : PairOn (Fuse.tag l) (Fuse.tag r) w z :=
    ⟨vw,vz,Fuse.stable c.stable,Fuse.stable c.stable',uw,uz,⟨_,_,_,up.regular reg,dw,dz'⟩⟩
  obtain ⟨a,pa,qa,h₁⟩ := peel c.first reg ds p q hi pw vw cw.clear ew
  obtain ⟨b,pb,qb,h₂⟩ := peel vt reg dt' j' k' hi' pz vz cz.clear ez
  refine ⟨w,z,D,by simpa [names] using pw.length_eq.symm,
    ⟨G,m,o,a,b,up.regular reg,dw,dz',cw.clear,cz.clear,pa,qa,pb,qb,?_⟩,
    pair.reduction_any D (pw.symm.trans (perm.trans pz)).cons_inv,ew,ez.symm ▸ eq⟩
  intro x y
  rw [h₁,h₂,matchAll,keep,pin]

/-- Recursive removal incurs zero runs. The bound is independent
of the number of matching pairs and of the lengths of their words. -/
theorem Together.connect {s t : State} {l r : Tag} (h : Together s t) (c : PairOn l r s t) (eq : I l r s = I l r t) :
    Cost (SmallSize.bound 7) s t := by
  by_cases size : 7 < s.1.length
  · obtain ⟨w,z,D,len,next,red,ew,ez⟩ := h.step c size
    have vw : Proper (expandState D w) := ew.symm ▸ c.first
    have vz := ez.proper c.second
    have left : Cost 0 s (expandState D w) := by rw [ew]; exact (Equivalent.refl _).cost
    have full := c.follow vw vz left ez.cost
    have parity := red.parity full (c.agree eq left ez.cost)
    have path := Together.connect next red.pair parity
    have lift := path.expand red.pair.first.1 vw.1 vz.1
    rw [ew] at lift
    exact lift.equiv (Equivalent.refl _) ez.symm
  obtain ⟨_,_,_,_,_,_,_,_,cs,ct,p,q,j,k,_⟩ := h
  have a := ClearBase.marked (s := s) ⟨cs,_,p,q⟩
  have lower := size_lower a
  exact on_seven c eq (by omega) a (ClearBase.marked ⟨ct,_,j,k⟩)
termination_by s.1.length

theorem Together.iff (h : Together s t) (c : PairOn l r s t) :
    I l r s = I l r t ↔ Cost (SmallSize.bound 7) s t ∧ Cost (SmallSize.bound 7) t s :=
  ⟨fun eq => ⟨h.connect c eq,h.symm.connect c.symm eq.symm⟩,
    fun a => a.1.parity c.first.1 c.stable c.stable' c.left⟩

end Qwe.Rauzy.Seven
