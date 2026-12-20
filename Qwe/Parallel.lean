import Qwe.Marked

/-!
# A parallel pair in the small-rank case of §6.1

If T and B never agree, each component contains at least four points.
Counting those points over the distinct components gives 4r ≤ 2n,
so μ = n − r ≤ 5 forces n ≤ 10.
-/
namespace Qwe.Rauzy.Marked
open Diagram

variable {s : State} {F : Frame} {m : Place}

private theorem nodup_classes (F : Frame) : (classes F).Nodup := by
  classical
  suffices ∀ l : List (Point → Prop), l.eraseDups.Nodup from this _
  intro l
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
      · have le : (l.filter (fun b => !(b == c))).length ≤ l.length :=
          List.length_filter_le _ _
        simp at n
        omega

private theorem crosses (h : Displays F m s) (r : Regular F) (b : Bool)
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

private theorem four_points (h : Displays F m s) (r : Regular F)
    (no : ∀ x ∈ F.points, T F x ≠ B F x)
    (c : Point → Prop) (hc : c ∈ classes F) :
    ∃ ps : List Point, ps.Nodup ∧ ps.length = 4 ∧
      ∀ y ∈ ps, y ∈ F.points ∧ Connected F y = c := by
  classical
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp (List.mem_eraseDups.mp hc)
  have t := (h.gap_perfect r false).closed hx
  have b := (h.gap_perfect r true).closed hx
  have tb := (h.gap_perfect r true).closed t.1
  change T F x ∈ F.points ∧ T F x ≠ x ∧ T F (T F x) = x at t
  change B F x ∈ F.points ∧ B F x ≠ x ∧ B F (B F x) = x at b
  change B F (T F x) ∈ F.points ∧ B F (T F x) ≠ T F x ∧ B F (B F (T F x)) = T F x at tb
  have diff := no x hx
  have ne : B F (T F x) ≠ x := by
    intro e
    exact diff (tb.2.2.symm.trans (congrArg (B F) e))
  have sep : B F (T F x) ≠ B F x := by
    intro e
    exact t.2.1 (tb.2.2.symm.trans ((congrArg (B F) e).trans b.2.2))
  have xt : Connected F x (T F x) := crosses h r false x hx
  have xb : Connected F x (B F x) := crosses h r true x hx
  have xtb : Connected F x (B F (T F x)) := xt.trans (crosses h r true _ t.1)
  refine ⟨[x,T F x,B F x,B F (T F x)],?_,rfl,?_⟩
  · simp [List.nodup_cons,Ne.symm t.2.1,Ne.symm b.2.1,Ne.symm ne,
      diff,Ne.symm tb.2.1,Ne.symm sep]
  · intro y hy
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
    rcases hy with rfl | rfl | rfl | rfl
    · exact ⟨hx,rfl⟩
    · exact ⟨t.1,(same_class _ _).mpr xt.symm⟩
    · exact ⟨b.1,(same_class _ _).mpr xb.symm⟩
    · exact ⟨tb.1,(same_class _ _).mpr xtb.symm⟩

/-- The four witnesses for each component can be chosen disjointly. -/
private theorem choose_points (h : Displays F m s) (r : Regular F)
    (no : ∀ x ∈ F.points, T F x ≠ B F x)
    (cs : List (Point → Prop)) (nd : cs.Nodup) (sub : cs ⊆ classes F) :
    ∃ ps : List Point, ps.Nodup ∧ ps.length = 4 * cs.length ∧
      ∀ y ∈ ps, y ∈ F.points ∧ Connected F y ∈ cs := by
  induction cs with
  | nil => exact ⟨[],.nil,rfl,by simp⟩
  | cons c cs ih =>
    obtain ⟨fresh,tail⟩ := List.nodup_cons.mp nd
    obtain ⟨us,nu,lu,hu⟩ := four_points h r no c (sub List.mem_cons_self)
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

theorem no_parallel_bound (h : Displays F m s) (r : Regular F)
    (no : ∀ x ∈ F.points, T F x ≠ B F x) :
    4 * (classes F).length ≤ F.points.length := by
  obtain ⟨ps,nd,eq,ok⟩ := choose_points h r no _ (nodup_classes F) (List.Subset.refl _)
  rw [← eq]
  exact nd.length_le_of_subset (fun _ m => (ok _ m).1)

theorem small_parallel (v : Valid s) (d : Distinct s) (small : mu s ≤ 5)
    (big : 10 < s.1.length) :
    ∃ x ∈ (frame s).points, Diagram.T (frame s) x = Diagram.B (frame s) x := by
  obtain ⟨r,len,m,h⟩ := frame_ok v d
  apply Classical.byContradiction
  intro no
  have bound := no_parallel_bound h r (fun x hx e => no ⟨x,hx,e⟩)
  rw [mu_eq v d,cycles] at small
  omega

end Qwe.Rauzy.Marked
