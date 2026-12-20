import Qwe.NearExchange

/-! A marked edge can be contracted even at the common start.
In this case only the losing prefix changes. -/
namespace Qwe.Rauzy.Near
open Select Promote Chains Merge Diagram Distribution
variable {s t : State} {F : Frame} {m : Place} {x y z : Cell}
    {h g k : Signed.Row} {a b : Point}

structure Front (s t : State) (x y : Cell) (h : Signed.Row) : Prop where
  good : Cleared t
  part : Emb t s id
  mem : y.name ∈ names t.1
  ne : y.name ≠ Y t
  rot : Rotate s ((merged x y h).expand t)

def Peel (s : State) (F : Frame) (g h : Signed.Row) :=
  ∃ t n x y j, Front s t x y j ∧ Displays F n t ∧
    ((x.gap = g ∧ j = h) ∨ (x.gap = Signed.bar g ∧ j = Signed.bar h))

theorem at_start (c : Cleared s) (d : Displays (extend F a b g h) m s)
    (r : Regular (extend F a b g h)) (st : b = initial m F.root s.1) : Peel s F g h := by
  have up : (a,initial m F.root s.1,g) ∈ (extend F a b g h).top := by
    rw [←st]; exact List.mem_cons_self
  have dn : (a,initial m F.root s.1,h) ∈ (extend F a b g h).bottom := by
    rw [←st]; exact List.mem_cons_self
  obtain ⟨x,y,z,u,v,l,k,e,ex,ey,eg⟩ := terminal_read c d r up dn
  subst s
  have rotate := exchange x y z u v h l k
  have p := (rotate.both c).2.2
  obtain ⟨n,di,fx,fy⟩ := exchange_display c d
  have e1 := fx.trans ex
  have e2 := fy.trans (ey.trans st.symm)
  have dj : Displays F (fuse n x y) (joined y z u v l k) := by
    have e : (if exit n x = a then h else Signed.bar h) = h := ite_eq_left e1
    refine (removed (x := x) (y := y) (u := []) (w := u ++ [(⟨z.name,z.sign,l⟩ : Cell)])
      (p := z::v) (q := []) (d := false) (k := k) (m := n)
      ?_ r ?_ (.inl ⟨e1,e2,eg⟩)).1
    · rw [e]; exact di
    · rw [e]; exact p.1
  obtain ⟨vj,df,ir,eq⟩ := contract (x := x) (y := y) (u := []) (w := u ++ [(⟨z.name,z.sign,l⟩ : Cell)])
    (r := z::v) (t := []) (d := false) (k := k) (h := h) p.1 p.2.2
    (by simp)
  obtain ⟨cj,em,ny⟩ := terminal_drop c ⟨vj,df,ir⟩
  exact ⟨_,_,x,y,h,⟨cj,em,by simp [joined,fold,names],ny,by unfold joined; rw [eq]; exact rotate⟩,
    dj,.inl ⟨eg,rfl⟩⟩

/-- Away from the common start, contraction preserves its location
and reconstruction requires no rotation. -/
theorem peel_free (c : Cleared s) (d : Displays (extend F a b g h) m s)
    (r : Regular (extend F a b g h))
    (f : a ≠ initial m F.root s.1) (e : b ≠ initial m F.root s.1) :
    ∃ t n x y j, Front s t x y j ∧ Displays F n t ∧
      initial n F.root t.1 = initial m F.root s.1 ∧
      (merged x y j).expand t = s ∧
      ((x.gap = g ∧ j = h) ∨ (x.gap = Signed.bar g ∧ j = Signed.bar h)) := by
  have ab : (a,b,g) ∈ (extend F a b g h).top := List.mem_cons_self
  have bb : (a,b,h) ∈ (extend F a b g h).bottom := List.mem_cons_self
  have diff := c.root d r
  have na : a ≠ F.root := fun eq => diff (by
    change T _ F.root = B _ F.root
    rw [←eq]; exact (Splice.partner_of_mem r.top ab).trans (Splice.partner_of_mem r.bottom bb).symm)
  have nb : b ≠ F.root := fun eq => diff (by
    change T _ F.root = B _ F.root
    rw [←eq]; exact (Splice.partner_of_mem r.top (d.reverse (b := false) ab)).trans
      (Splice.partner_of_mem r.bottom (d.reverse (b := true) bb)).symm)
  obtain ⟨x,y,u,w,p,q,z,k,rfl,dir⟩ := parallel_reads d r c.ok.1 ab bb na nb f e
  let j := if exit m x = a then h else Signed.bar h
  obtain ⟨dis,same⟩ := removed d r c.ok.1 dir
  obtain ⟨v,n,ir,eq⟩ := contract c.ok.1 c.ok.2.2 (Nat.lt_of_lt_of_le (by decide : 2 < 4) c.size)
  obtain ⟨cj,em,ny⟩ := split_keep (x := x) (y := y) (u := u) (v := w)
    (p := p) (q := q) (d := z) (h := j) (k := k) c ⟨v,n,ir⟩
  refine ⟨_,_,x,y,j,⟨cj,em,by simp [fold,names],ny,?_⟩,dis,same,?_,?_⟩
  · unfold j; rw [eq]; exact Rotate.refl c.ok
  · exact eq
  · rcases dir with ⟨j1,_,g1⟩|⟨j1,_,g1⟩
    · exact .inl ⟨g1,ite_eq_left j1⟩
    · have ba : b ≠ a := by
        have m : (a::b::F.top.map Prod.fst).Nodup := r.top
        exact fun eq => (List.nodup_cons.mp m).1 (by simp [eq])
      exact .inr ⟨g1,ite_eq_right (fun eq => ba (j1.symm.trans eq))⟩


theorem at_start_left (c : Cleared s) (d : Displays (extend F a b g h) m s)
    (r : Regular (extend F a b g h)) (f : a = initial m F.root s.1) : Peel s F g h := by
    have top := (both_reverse a b g).append_right F.top
    have bot := (both_reverse a b h).append_right F.bottom
    have dis : Displays (extend F b a (Signed.bar g) (Signed.bar h)) m s :=
      ⟨d.meet,d.top.trans top.symm,d.bottom.trans bot.symm⟩
    have reg : Regular (extend F b a (Signed.bar g) (Signed.bar h)) :=
      ⟨(top.symm.map _).nodup r.top,(bot.symm.map _).nodup r.bottom,
        (top.map _).trans (r.shared.trans (bot.symm.map _))⟩
    obtain ⟨t,n,x,y,j,l,v,eq⟩ := at_start c dis reg f
    exact ⟨t,n,x,y,j,l,v,by simpa [or_comm] using eq⟩

theorem peel (c : Cleared s) (d : Displays (extend F a b g h) m s)
    (r : Regular (extend F a b g h)) : Peel s F g h := by
  by_cases e : b = initial m F.root s.1
  · exact at_start c d r e
  by_cases f : a = initial m F.root s.1
  · exact at_start_left c d r f
  obtain ⟨t,n,x,y,j,l,v,_,_,eq⟩ := peel_free c d r f e
  exact ⟨t,n,x,y,j,l,v,eq⟩

/-- The order of removal can be fixed once for the entire frame.
Sharing the same order lets all states use a single named marker list. -/
theorem remove_all (M : Kit) {L : List Nat} (c : Cleared s)
    (d : Displays (M.insert F L) m s) (r : Regular (M.insert F L)) :
    ∃ t n w, Cleared t ∧ Emb t s id ∧ Displays F n t ∧ Rotate s w ∧
      M.Rebuild L t w := by
  induction L generalizing s m with
  | nil =>
    exact ⟨s,m,s,c,⟨fun _ _ e => e,id,rfl,rfl,fun _ => Iff.rfl,
      fun _ _ => Iff.rfl,fun _ _ => Iff.rfl⟩,d,Rotate.refl c.ok,.nil _⟩
  | cons i L ih =>
    change Displays (extend (M.insert F L) (M.pin i false) (M.pin i true) (M.top i) (M.bottom i)) m s at d
    change Regular (extend (M.insert F L) (M.pin i false) (M.pin i true) (M.top i) (M.bottom i)) at r
    obtain ⟨t,k,x,y,j,part,e,dir⟩ := peel c d r
    obtain ⟨w,n,l,cw,em,dw,rot,reb⟩ := ih part.good e (regular r)
    have moved := part.rot.trans (rot.merged x y j part.good part.ne)
    have good := rot.valid part.good.ok.1
    have hit : y.name ∈ names l.1 := good.2.mem_iff.mpr (by
      rw [←rot.1]; exact part.good.ok.1.2.mem_iff.mp part.mem)
    refine ⟨w,n,_,cw,em.trans part.part,dw,moved,?_⟩
    rcases dir with ⟨p,q⟩|⟨p,q⟩
    · exact .cons i false x y j reb good hit p q
    exact .cons i true x y j reb good hit p q

end Qwe.Rauzy.Near
