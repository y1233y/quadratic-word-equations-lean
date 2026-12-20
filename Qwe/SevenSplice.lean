import Qwe.Matching

/-! Contract the two edges incident with a deleted pair in one matching.
Each incidence is read outwards from the deleted endpoint. This fixes both
gap words even when the two rows traverse that pair in opposite directions. -/
namespace Qwe.Rauzy.Diagram

def Splice (E : List Arc) (x y a b : Point) (gx gy : Signed.Row) (tail : List Arc) : Prop :=
  (both x a gx ++ both y b gy ++ tail).Perm E

namespace Splice

variable {F : Frame} {E u v : List Arc} {x y a b c d z w : Point}
  {gx gy kx ky g : Signed.Row}

theorem swap (p : Splice E x y a b gx gy u) : Splice E y x b a gy gx u :=
  (List.perm_append_comm.append_right u).trans p

theorem left (p : Splice E x y a b gx gy u) : (x,a,gx) ∈ E :=
  p.mem_iff.mp List.mem_cons_self

theorem right (p : Splice E x y a b gx gy u) : (y,b,gy) ∈ E :=
  p.swap.left

theorem left_back (p : Splice E x y a b gx gy u) : (a,x,Signed.bar gx) ∈ E :=
  p.mem_iff.mp (List.mem_cons_of_mem _ List.mem_cons_self)

theorem right_back (p : Splice E x y a b gx gy u) : (b,y,Signed.bar gy) ∈ E :=
  p.swap.left_back

theorem points (p : Splice E x y a b gx gy u) (slot : Signed.Row) :
    (E.map Prod.fst).Perm (x :: y :: (both a b slot ++ u).map Prod.fst) :=
  (p.symm.map Prod.fst).trans (.cons x (.swap y a _))

theorem nodup (p : Splice E x y a b gx gy u) (nd : (E.map Prod.fst).Nodup)
    (slot : Signed.Row) : ((both a b slot ++ u).map Prod.fst).Nodup :=
  (List.nodup_cons.mp (List.nodup_cons.mp ((p.points slot).nodup nd)).2).2

theorem regular (top : Splice F.top x y a b gx gy u) (bottom : Splice F.bottom x y c d kx ky v)
    (r : Regular F) (s t : Signed.Row) :
    Regular ⟨F.root,both a b s ++ u,both c d t ++ v⟩ :=
  ⟨top.nodup r.top s,bottom.nodup r.bottom t,
    ((top.points s).symm.trans (r.shared.trans (bottom.points t))).cons_inv.cons_inv⟩

/-- Endpoint lookup for directed arcs only needs uniqueness at the source. -/
theorem partner_of_mem (nd : (E.map Prod.fst).Nodup) (h : (x,y,g) ∈ E) :
    partner (endpoints E) x = y := by
  have nd' : ((endpoints E).map Prod.fst).Nodup := by
    simpa [endpoints,Function.comp_def] using nd
  have mem : (x,y) ∈ endpoints E :=
    List.mem_map_of_mem (f := fun t : Arc => (t.1,t.2.1)) h
  have lookup : (endpoints E).lookup x = some y := by
    obtain ⟨l,r,eq⟩ := List.mem_iff_append.mp mem
    rw [eq,List.map_append] at nd'
    refine List.lookup_eq_some_iff.mpr ⟨l,r,eq,?_⟩
    intro t m
    have ne : t.1 ≠ x := (List.nodup_append.mp nd').2.2 _
      (List.mem_map_of_mem m) _ List.mem_cons_self
    simpa using ne.symm
  rw [partner,lookup]
  rfl

theorem unique (p : Splice E x y a b gx gy u) (q : Splice E x y c d kx ky v)
    (nd : (E.map Prod.fst).Nodup) :
    a = c ∧ b = d ∧ gx = kx ∧ gy = ky ∧ u.Perm v := by
  obtain rfl := (partner_of_mem nd p.left).symm.trans (partner_of_mem nd q.left)
  obtain rfl := (partner_of_mem nd p.right).symm.trans (partner_of_mem nd q.right)
  obtain rfl := (get_label nd p.left).symm.trans (get_label nd q.left)
  obtain rfl := (get_label nd p.right).symm.trans (get_label nd q.right)
  exact ⟨rfl,rfl,rfl,rfl,(List.perm_append_left_iff _).mp (p.trans q.symm)⟩


theorem survives (p : Splice E x y a b gx gy u) (slot : Signed.Row)
    (edge : (z,w,g) ∈ E) (zx : z ≠ x) (zy : z ≠ y) (wx : w ≠ x) (wy : w ≠ y) :
    (z,w,g) ∈ both a b slot ++ u := by
  have h := p.mem_iff.mpr edge
  simp only [both,List.cons_append,List.nil_append,List.mem_cons,Prod.mk.injEq] at h
  exact List.mem_append_right _ (by simp [zx,zy,wx,wy] at h; exact h)

theorem new_edge (p : Splice E x y a b gx gy u) (nd : (E.map Prod.fst).Nodup)
    (slot : Signed.Row) :
    let L := both a b slot ++ u
    partner (endpoints L) a = b ∧ partner (endpoints L) b = a ∧
    label L a = slot ∧ label L b = Signed.bar slot := by
  have new := p.nodup nd slot
  have fwd : (a,b,slot) ∈ both a b slot ++ u := List.mem_cons_self
  have back : (b,a,Signed.bar slot) ∈ both a b slot ++ u :=
    List.mem_cons_of_mem _ List.mem_cons_self
  exact ⟨partner_of_mem new fwd,partner_of_mem new back,get_label new fwd,get_label new back⟩

theorem keep (p : Splice E x y a b gx gy u) (nd : (E.map Prod.fst).Nodup)
    (slot : Signed.Row) (hz : z ∈ E.map Prod.fst) (zx : z ≠ x) (zy : z ≠ y)
    (za : z ≠ a) (zb : z ≠ b) :
    let L := both a b slot ++ u
    partner (endpoints L) z = partner (endpoints E) z ∧ label L z = label E z := by
  obtain ⟨⟨z,w,g⟩,edge,rfl⟩ := List.mem_map.mp hz
  have rest := p.mem_iff.mpr edge
  simp [both,zx,zy,za,zb] at rest
  have edge' := List.mem_append_right (both a b slot) rest
  have new := p.nodup nd slot
  exact ⟨(partner_of_mem new edge').trans (partner_of_mem nd edge).symm,
    (get_label new edge').trans (get_label nd edge).symm⟩

theorem distinct (p : Splice E x y a b gx gy u) (nd : (E.map Prod.fst).Nodup) :
    [x,y,a,b].Nodup := by
  have ok := (p.points []).nodup nd
  change ([x,y,a,b] ++ u.map Prod.fst).Nodup at ok
  exact (List.nodup_append.mp ok).1

private theorem extract {l : List Arc} (nd : (l.map Prod.fst).Nodup) (sub : l ⊆ E) :
    ∃ t, (l ++ t).Perm E := by
  induction l generalizing E with
  | nil => exact ⟨E,.rfl⟩
  | cons e l ih =>
    obtain ⟨a,b,rfl⟩ := List.append_of_mem (sub List.mem_cons_self)
    have perm : (a ++ e :: b).Perm (e :: (a ++ b)) := List.perm_middle
    obtain ⟨out,rest⟩ := List.nodup_cons.mp nd
    have small : l ⊆ a ++ b := by
      intro i m
      have ne : i ≠ e := by
        rintro rfl
        exact out (List.mem_map_of_mem m)
      exact (List.mem_cons.mp (perm.mem_iff.mp (sub (List.mem_cons_of_mem _ m)))).resolve_left ne
    obtain ⟨u,p⟩ := ih rest small
    exact ⟨u,(List.Perm.cons e p).trans perm.symm⟩

/-- Every pair of different points not matched to each other admits a
splice. The two old partners and the outgoing readings are canonical. -/
theorem exists_of_ne {m : Place} {s : State} (disp : Displays F m s) (r : Regular F)
    (j : Bool) (hx : x ∈ F.points) (hy : y ∈ F.points) (ne : x ≠ y)
    (apart : partner (endpoints (F.row j)) x ≠ y) :
    let E := F.row j
    ∃ u, Splice E x y (partner (endpoints E) x) (partner (endpoints E) y)
      (label E x) (label E y) u := by
  have perfect := disp.gap_perfect r j
  let M := partner (endpoints (F.row j))
  have arc (z : Point) (hz : z ∈ F.points) : (z,M z,label (F.row j) z) ∈ F.row j := by
    obtain ⟨⟨z,w,g⟩,e,rfl⟩ := List.mem_map.mp ((r.row_support j).mem_iff.mpr hz)
    have nd := r.row_nodup j
    change (z,partner (endpoints (F.row j)) z,label (F.row j) z) ∈ F.row j
    rwa [partner_of_mem nd e,get_label nd e]
  have nx : M x ≠ x := (perfect.closed hx).2.1
  have ny : M y ≠ y := (perfect.closed hy).2.1
  have xx : M (M x) = x := (perfect.closed hx).2.2
  have yy : M (M y) = y := (perfect.closed hy).2.2
  have neq : M x ≠ M y := fun eq => ne (xx.symm.trans ((congrArg M eq).trans yy))
  have nxy : x ≠ M y := fun eq => apart ((congrArg M eq).trans yy)
  have axy : M x ≠ y := apart
  apply extract
  · change [x,M x,y,M y].Nodup
    simp [ne,nx.symm,ny.symm,neq,nxy,axy]
  · intro z hz
    simp only [both,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl|rfl|rfl|rfl
    · exact arc x hx
    · exact disp.reverse (arc x hx)
    · exact arc y hy
    · exact disp.reverse (arc y hy)

end Splice
end Qwe.Rauzy.Diagram
