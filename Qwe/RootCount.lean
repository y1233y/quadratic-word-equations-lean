import Qwe.Parallel
import Qwe.RootIntervals

/-! §13.3. Each component which is a parallel pair uses two points.
All other components use at least four points. Giving a second copy
of each point on a parallel pair allows uniform counting by fours. -/
namespace Qwe.Rauzy.Marked
open Diagram

def freePoint (F : Frame) (x : Point) : Bool := T F x != B F x
def nonparallel (F : Frame) (m : Place) (u : Row) :=
  u.countP (fun c => freePoint F (exit m c))

variable {s t : State} {F : Frame} {m : Place}

namespace Count
private def tokens (F : Frame) :=
  (F.points.map (fun x => (x,false))) ++
    ((F.points.filter (fun x => !freePoint F x)).map (fun x => (x,true)))

private theorem plain {x : Point} (hx : x ∈ F.points) : (x,false) ∈ tokens F :=
  List.mem_append_left _ (List.mem_map.mpr ⟨x,hx,rfl⟩)

private theorem extra {x : Point} (hx : x ∈ F.points) (p : T F x = B F x) :
    (x,true) ∈ tokens F :=
  List.mem_append_right _ (List.mem_map.mpr ⟨x,List.mem_filter.mpr
    ⟨hx,by simp [freePoint,p]⟩,rfl⟩)

private theorem different (l : List (Point → Prop)) :
    letI := Classical.propDecidable
    l.eraseDups.Nodup := by
  classical
  induction n : l.length using Nat.strongRecOn generalizing l with
  | ind n ih =>
    cases l with
    | nil => exact .nil
    | cons c l =>
      rw [List.eraseDups_cons,List.nodup_cons]
      refine ⟨?_,ih _ ?_ _ rfl⟩
      · intro mem
        have e := (List.mem_filter.mp (List.mem_eraseDups.mp mem)).2
        simp at e
      · have le := List.length_filter_le (fun b => !(b == c)) l
        simp at n
        omega

private theorem edge (h : Displays F m s) (r : Regular F) (b : Bool)
    (x : Point) (hx : x ∈ F.points) :
    Connected F x (partner (endpoints (F.row b)) x) := by
  have p := h.gap_perfect r b
  obtain ⟨⟨a,c⟩,e,eq⟩ := List.mem_map.mp (p.support.mem_iff.mpr hx)
  change a = x at eq
  subst a
  rw [p.get e]
  obtain ⟨⟨u,v,g⟩,mem,k⟩ := List.mem_map.mp e
  change (u,v) = (x,c) at k
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj k
  cases b with
  | false => exact .edge (List.mem_append_left _ mem)
  | true => exact .edge (List.mem_append_right _ mem)

private theorem witnesses (h : Displays F m s) (r : Regular F)
    (c : Point → Prop) (hc : c ∈ classes F) :
    ∃ ps : List (Point × Bool), ps.Nodup ∧ ps.length = 4 ∧
      ∀ y ∈ ps, y ∈ tokens F ∧ Connected F y.1 = c := by
  classical
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp (List.mem_eraseDups.mp hc)
  have t := (h.gap_perfect r false).closed hx
  have b := (h.gap_perfect r true).closed hx
  have tb := (h.gap_perfect r true).closed t.1
  change T F x ∈ F.points ∧ T F x ≠ x ∧ T F (T F x) = x at t
  change B F x ∈ F.points ∧ B F x ≠ x ∧ B F (B F x) = x at b
  change B F (T F x) ∈ F.points ∧ B F (T F x) ≠ T F x ∧ B F (B F (T F x)) = T F x at tb
  have xt : Connected F x (T F x) := edge h r false x hx
  have xb : Connected F x (B F x) := edge h r true x hx
  have xtb : Connected F x (B F (T F x)) := xt.trans (edge h r true _ t.1)
  by_cases diff : T F x = B F x
  · have pp : T F (T F x) = B F (T F x) := by rw [t.2.2,diff,b.2.2]
    refine ⟨[(x,false),(T F x,false),(x,true),(T F x,true)],?_,rfl,?_⟩
    · simp [List.nodup_cons,Ne.symm t.2.1]
    · intro y hy
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
      rcases hy with rfl|rfl|rfl|rfl
      · exact ⟨plain hx,rfl⟩
      · exact ⟨plain t.1,(same_class _ _).mpr xt.symm⟩
      · exact ⟨extra hx diff,rfl⟩
      · exact ⟨extra t.1 pp,(same_class _ _).mpr xt.symm⟩
  have ne : B F (T F x) ≠ x := by
    intro e
    exact diff (tb.2.2.symm.trans (congrArg (B F) e))
  have sep : B F (T F x) ≠ B F x := by
    intro e
    exact t.2.1 (tb.2.2.symm.trans ((congrArg (B F) e).trans b.2.2))
  refine ⟨[(x,false),(T F x,false),(B F x,false),(B F (T F x),false)],?_,rfl,?_⟩
  · simp [List.nodup_cons,Ne.symm t.2.1,Ne.symm b.2.1,Ne.symm ne,
      diff,Ne.symm tb.2.1,Ne.symm sep]
  · intro y hy
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
    rcases hy with rfl|rfl|rfl|rfl
    · exact ⟨plain hx,rfl⟩
    · exact ⟨plain t.1,(same_class _ _).mpr xt.symm⟩
    · exact ⟨plain b.1,(same_class _ _).mpr xb.symm⟩
    · exact ⟨plain tb.1,(same_class _ _).mpr xtb.symm⟩

private theorem allocate (h : Displays F m s) (r : Regular F)
    (cs : List (Point → Prop)) (nd : cs.Nodup) (sub : cs ⊆ classes F) :
    ∃ ps : List (Point × Bool), ps.Nodup ∧ ps.length = 4 * cs.length ∧
      ∀ y ∈ ps, y ∈ tokens F ∧ Connected F y.1 ∈ cs := by
  induction cs with
  | nil => exact ⟨[],.nil,rfl,by simp⟩
  | cons c cs ih =>
    obtain ⟨fresh,tail⟩ := List.nodup_cons.mp nd
    obtain ⟨us,nu,lu,hu⟩ := witnesses h r c (sub List.mem_cons_self)
    obtain ⟨vs,nv,lv,hv⟩ := ih tail (fun _ e => sub (List.mem_cons_of_mem _ e))
    refine ⟨us ++ vs,List.nodup_append.mpr ⟨nu,nv,?_⟩,?_,?_⟩
    · intro x hx y hy eq
      subst y
      exact fresh ((hu x hx).2 ▸ (hv x hy).2)
    · rw [List.length_append,lu,lv,List.length_cons]
      omega
    · intro x hx
      rcases List.mem_append.mp hx with q | q
      · exact ⟨(hu _ q).1,List.mem_cons.mpr (.inl (hu _ q).2)⟩
      · exact ⟨(hv _ q).1,List.mem_cons_of_mem _ (hv _ q).2⟩

theorem resources (h : Displays F m s) (r : Regular F) :
    4 * (classes F).length + F.points.countP (freePoint F) ≤ 2 * F.points.length := by
  classical
  obtain ⟨ps,nd,len,mem⟩ := allocate h r _ (different _) (List.Subset.refl (classes F))
  have bound := nd.length_le_of_subset (l₂ := tokens F) (fun _ h => (mem _ h).1)
  rw [tokens,List.length_append,List.length_map,List.length_map,←List.countP_eq_length_filter] at bound
  have split (l : List Point) :
      l.countP (fun x => !freePoint F x) + l.countP (freePoint F) = l.length := by
    induction l with
    | nil => rfl
    | cons x xs ih =>
      cases e : freePoint F x <;> simp [e] <;> omega
  change ps.length = 4 * (classes F).length at len
  have := split F.points
  omega

theorem partners {a b : Point} {g : Signed.Row} {j : Bool}
    (h : Displays F m s) (r : Regular F) (e : (a,b,g) ∈ F.row j) :
    freePoint F a = freePoint F b := by
  have f := (h.gap_perfect r j).get (x := a) (y := b)
    (List.mem_map_of_mem (f := fun x : Arc => (x.1,x.2.1)) e)
  have l := (h.gap_perfect r j).get (x := b) (y := a)
    (List.mem_map_of_mem (f := fun x : Arc => (x.1,x.2.1)) (h.reverse e))
  have ma : a ∈ F.points :=
    (r.row_support j).mem_iff.mp (List.mem_map_of_mem (f := Prod.fst) e)
  have mb : b ∈ F.points :=
    (r.row_support j).mem_iff.mp (List.mem_map_of_mem (f := Prod.fst) (h.reverse e))
  have eq : T F a = B F a ↔ T F b = B F b := by
    cases j with
    | false =>
      change T F a = b at f
      change T F b = a at l
      have fa : B F (B F a) = a := ((h.gap_perfect r true).closed ma).2.2
      have fb : B F (B F b) = b := ((h.gap_perfect r true).closed mb).2.2
      rw [f,l]; grind
    | true =>
      change B F a = b at f
      change B F b = a at l
      have fa : T F (T F a) = a := ((h.gap_perfect r false).closed ma).2.2
      have fb : T F (T F b) = b := ((h.gap_perfect r false).closed mb).2.2
      rw [f,l]; grind
  apply Bool.eq_iff_iff.mpr
  simp [freePoint,eq]

private theorem pairs (h : Displays F m s) (r : Regular F) (b : Bool) (u : Row)
    (sub : gaps m F.root u ⊆ F.row b) :
    ((gaps m F.root u).map Prod.fst).countP (freePoint F) = 2 * nonparallel F m u := by
  induction u with
  | nil => rfl
  | cons x u ih =>
    have edge := sub (show (exit m x,initial m F.root u,x.gap) ∈ gaps m F.root (x::u)
      from List.mem_cons_self)
    have same := partners h r edge
    have rest := ih (fun _ mem => sub (List.mem_append_right _ mem))
    unfold nonparallel at rest ⊢
    simp only [gaps,both,List.cons_append,List.nil_append,List.map_cons,List.countP_cons,same,rest]
    omega

theorem double (h : Displays F m s) (r : Regular F) (j : Bool) :
    F.points.countP (freePoint F) = 2 * nonparallel F m (side s j) := by
  have p := ((h.row j).map Prod.fst).trans (r.row_support j)
  rw [← p.countP_eq (freePoint F)]
  exact pairs h r j _ (fun _ mem => (h.row j).mem_iff.mp mem)

end Count

theorem nonparallel_shared (h : Displays (frame s) m t) (v : Valid s)
    (d : Distinct s) (j : Bool) : nonparallel (frame s) m (side t j) ≤ 2 * mu s := by
  obtain ⟨r,len,_⟩ := frame_ok v d
  have bound := Count.resources h r
  rw [Count.double h r j,len] at bound
  rw [mu_eq v d,cycles]
  omega

theorem nonparallel_bound (h : Displays (frame s) m s) (v : Valid s)
    (d : Distinct s) (j : Bool) : nonparallel (frame s) m (side s j) ≤ 2 * mu s :=
  nonparallel_shared h v d j

theorem nonparallel_small (h : Displays (frame s) m t) (v : Valid s) (d : Distinct s)
    (small : mu s ≤ 5) (j : Bool) : nonparallel (frame s) m (side t j) ≤ 10 :=
  Nat.le_trans (nonparallel_shared h v d j) (Nat.mul_le_mul_left _ small)

/-- A cycle containing a nonparallel root has at least two top edges.
The root and both its neighbours are distinct nonparallel points. -/
theorem nonparallel_min (d : Displays F m s) (r : Regular F)
    (clear : T F F.root ≠ B F F.root) : 2 ≤ nonparallel F m s.1 := by
  have ht : Perfect F.points (endpoints F.top) := d.gap_perfect r false
  have hb : Perfect F.points (endpoints F.bottom) := d.gap_perfect r true
  have mem : F.root ∈ F.points := by
    apply Classical.byContradiction
    intro no
    have outside {l : List Pair} (h : Perfect F.points l) : partner l F.root = F.root := by
      have nil : l.lookup F.root = none := by
        apply List.lookup_eq_none_iff.mpr
        intro p hp
        have ne : F.root ≠ p.1 := fun eq =>
          no (h.support.mem_iff.mp (List.mem_map.mpr ⟨p,hp,eq.symm⟩))
        simpa using ne
      rw [partner,nil]
      rfl
    exact clear ((outside ht).trans (outside hb).symm)
  have top : T F F.root ∈ F.points ∧ T F F.root ≠ F.root ∧ T F (T F F.root) = F.root :=
    ht.closed mem
  have bot : B F F.root ∈ F.points ∧ B F F.root ≠ F.root ∧ B F (B F F.root) = F.root :=
    hb.closed mem
  have diffT : T F (T F F.root) ≠ B F (T F F.root) := by
    have back : B F (B F (T F F.root)) = T F F.root := (hb.closed top.1).2.2
    intro e
    rw [←e,top.2.2] at back
    exact clear back.symm
  have diffB : T F (B F F.root) ≠ B F (B F F.root) := by
    have back : T F (T F (B F F.root)) = B F F.root := (ht.closed bot.1).2.2
    intro e
    rw [e,bot.2.2] at back
    exact clear back
  have nd : [F.root,T F F.root,B F F.root].Nodup := by
    simp [Ne.symm top.2.1,Ne.symm bot.2.1,clear]
  have sub : [F.root,T F F.root,B F F.root] ⊆ F.points.filter (freePoint F) := by
    simp [List.cons_subset,freePoint,mem,top.1,bot.1,clear,diffT,diffB]
  have cap := nd.length_le_of_subset sub
  rw [←List.countP_eq_length_filter,Count.double d r false] at cap
  change 3 ≤ 2 * nonparallel F m s.1 at cap
  omega

end Qwe.Rauzy.Marked
