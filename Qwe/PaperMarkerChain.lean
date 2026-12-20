import Qwe.NearContraction

/-! First extend the positive chain at the common start (§14.1).
The variable y at its front stands for the entire chain U already
built. The penultimate variable H is joined to its left by the
rotation U X H D → H U X D of Near.exchange. Only when the common
start is free do we contract all remaining markers without rotating. -/
namespace Qwe.Rauzy.Near
open Select Promote Chains Merge Diagram Distribution
variable {s t : State} {F : Frame} {m : Place} {M : Kit} {L J : List Nat}

/-- Ordinary contractions now preserve the common start. -/
theorem stationary (c : Cleared s)
    (d : Displays (M.insert F L) m s) (r : Regular (M.insert F L))
    (off : initial m F.root s.1 ∉ M.points L) :
    ∃ t n, Cleared t ∧ Emb t s id ∧ Displays F n t ∧
      initial n F.root t.1 = initial m F.root s.1 ∧ M.Rebuild L t s := by
  induction L generalizing s m with
  | nil =>
    exact ⟨s,m,c,⟨fun _ _ e => e,id,rfl,rfl,fun _ => Iff.rfl,
      fun _ _ => Iff.rfl,fun _ _ => Iff.rfl⟩,d,rfl,.nil _⟩
  | cons i L ih =>
    change Displays (extend (M.insert F L) (M.pin i false) (M.pin i true)
      (M.top i) (M.bottom i)) m s at d
    change Regular (extend (M.insert F L) (M.pin i false) (M.pin i true)
      (M.top i) (M.bottom i)) at r
    change initial m F.root s.1 ∉ M.pin i false :: M.pin i true :: M.points L at off
    simp only [List.mem_cons,not_or] at off
    obtain ⟨t,k,x,y,j,part,e,fix,split,dir⟩ := peel_free c d r (Ne.symm off.1) (Ne.symm off.2.1)
    change initial k F.root t.1 = initial m F.root s.1 at fix
    obtain ⟨w,n,cw,em,dw,next,reb⟩ := ih part.good e (regular r) (by rw [fix]; exact off.2.2)
    refine ⟨w,n,cw,em.trans part.part,dw,next.trans fix,?_⟩
    rw [←split]
    rcases dir with ⟨p,q⟩|⟨p,q⟩
    · exact .cons i false x y j reb part.good.ok.1 part.mem p q
    exact .cons i true x y j reb part.good.ok.1 part.mem p q

/-- Reordering the list of markers does not change the fixed
diagram, its directed labels, or the displayed state. -/
private theorem reorder (d : Displays (M.insert F L) m s)
    (r : Regular (M.insert F L)) (p : L.Perm J) :
    Displays (M.insert F J) m s ∧ Regular (M.insert F J) := by
  have up : (M.insert F L).top.Perm (M.insert F J).top :=
    (p.flatMap_right (M.arcs false)).append_right _
  have dn : (M.insert F L).bottom.Perm (M.insert F J).bottom :=
    (p.flatMap_right (M.arcs true)).append_right _
  exact ⟨⟨d.meet,d.top.trans up,d.bottom.trans dn⟩,
    ⟨(up.map _).nodup r.top,(dn.map _).nodup r.bottom,
      (up.symm.map _).trans (r.shared.trans (dn.map _))⟩⟩

/-- The common-start marker is always processed first. The recursive
parameter L loses that marker, so there are at most |L| such rotations.
Expanding the joins combines every rotation into a single bottom run. -/
theorem head_chain {L : List Nat} {m : Place} {s : State} (c : Cleared s)
    (d : Displays (M.insert F L) m s) (r : Regular (M.insert F L)) :
    ∃ J t n w, L.Perm J ∧ Cleared t ∧ Emb t s id ∧ Displays F n t ∧
      Rotate s w ∧ M.Rebuild J t w := by
  by_cases onMark : initial m F.root s.1 ∈ M.points L
  · obtain ⟨i,mi,hit⟩ := List.mem_flatMap.mp onMark
    obtain ⟨l,q,eq⟩ := List.mem_iff_append.mp mi
    have p : L.Perm (i::(l ++ q)) := eq.symm ▸ List.perm_middle
    obtain ⟨di,ri⟩ := reorder d r p
    change Displays (extend (M.insert F (l ++ q)) (M.pin i false) (M.pin i true)
      (M.top i) (M.bottom i)) m s at di
    change Regular (extend (M.insert F (l ++ q)) (M.pin i false) (M.pin i true)
      (M.top i) (M.bottom i)) at ri
    have start : Peel s (M.insert F (l ++ q)) (M.top i) (M.bottom i) := by
      rcases List.mem_cons.mp hit with top|rest
      · exact at_start_left c di ri top.symm
      exact at_start c di ri (List.mem_singleton.mp rest).symm
    obtain ⟨t,k,x,y,j,part,e,dir⟩ := start
    obtain ⟨J,w,n,out,hJ,cw,em,dw,rot,reb⟩ := head_chain part.good e (regular ri)
    have moved := part.rot.trans (rot.merged x y j part.good part.ne)
    have good := rot.valid part.good.ok.1
    have kept : y.name ∈ names out.1 := good.2.mem_iff.mpr (by
      rw [←rot.1]; exact part.good.ok.1.2.mem_iff.mp part.mem)
    refine ⟨i::J,w,n,_,p.trans (hJ.cons i),cw,em.trans part.part,dw,moved,?_⟩
    rcases dir with ⟨a,b⟩|⟨a,b⟩
    · exact .cons i false x y j reb good kept a b
    exact .cons i true x y j reb good kept a b
  obtain ⟨t,n,ct,em,dt,_,reb⟩ := stationary c d r onMark
  exact ⟨L,t,n,s,.rfl,ct,em,dt,Rotate.refl c.ok,reb⟩
termination_by L.length
decreasing_by have len := p.length_eq; simp at len ⊢; omega

end Qwe.Rauzy.Near
