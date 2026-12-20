import Qwe.PaperDiagramCount
import Qwe.SevenRemaining

/-! When μ is six and more than seven names remain, there is a
point off the root cycle. On a root cycle of length at least six,
the point two steps from the root is away from both neighbors. -/
namespace Qwe.Rauzy.Seven
open Diagram Inversion

variable {s : State} {F : Frame} {m : Place} {y : Point}

theorem outside_point (v : Proper s) (d : Displays F m s) (reg : Regular F)
    (six : Marked.mu s = 6) (large : 7 < s.1.length) :
    ∃ y ∈ F.points, ¬ Marked.Connected F F.root y := by
  classical
  apply Classical.byContradiction
  intro no
  have all (x : Point) (hx : x ∈ F.points) : Marked.Connected F F.root x :=
    Classical.byContradiction fun h => no ⟨x,hx,h⟩
  have sub : Marked.classes F ⊆ [Marked.Connected F F.root] := by
    intro p hp
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp (List.mem_eraseDups.mp hp)
    exact List.mem_singleton.mpr ((Marked.same_class _ _).mpr (all x hx).symm)
  have one : (Marked.classes F).length ≤ 1 := (classes_nodup F).length_le_of_subset sub
  rw [Marked.mu_eq v.1 v.2.1,count_classes v d reg] at six
  omega

private theorem root_mem (v : Proper s) (d : Displays F m s) : F.root ∈ F.points := by
  have ne : s.1 ≠ [] := by
    obtain ⟨_,_,_,_,h,_,_⟩ := v.2.1
    change names s.1 = _ at h
    intro eq
    rw [eq] at h
    contradiction
  exact ((auxiliary_support m F.root ne).trans (d.top.map Prod.fst)).mem_iff.mp
    List.mem_cons_self

private theorem neighbor (reg : Regular F) (b : Bool) (a : y ∈ F.points) :
    Marked.Connected F y (partner (endpoints (F.row b)) y) := by
  obtain ⟨⟨y,z,g⟩,arc,rfl⟩ := List.mem_map.mp ((reg.row_support b).mem_iff.mpr a)
  rw [Splice.partner_of_mem (reg.row_nodup b) arc]
  cases b
  · exact .edge (List.mem_append_left _ arc)
  · exact .edge (List.mem_append_right _ arc)

theorem second_point (v : Proper s) (d : Displays F m s) (reg : Regular F)
    (long : T F (B F (T F F.root)) ≠ B F F.root) :
    let x := B F (T F F.root)
    x ∈ F.points ∧ Marked.Connected F F.root x ∧
      x ≠ F.root ∧ x ≠ T F F.root ∧ x ≠ B F F.root := by
  have root := root_mem v d
  have top : T F F.root ∈ F.points ∧ T F F.root ≠ F.root ∧ T F (T F F.root) = F.root :=
    (d.gap_perfect reg false).closed root
  have bot : B F (B F F.root) = F.root := ((d.gap_perfect reg true).closed root).2.2
  let x := B F (T F F.root)
  have step : x ∈ F.points ∧ x ≠ T F F.root ∧ B F x = T F F.root :=
    (d.gap_perfect reg true).closed top.1
  refine ⟨step.1,.trans (neighbor reg false root) (neighbor reg true top.1),?_,step.2.1,?_⟩
  · intro eq
    exact long ((congrArg (T F) eq).trans (step.2.2.symm.trans (congrArg (B F) eq)))
  · intro eq
    exact top.2.1 (step.2.2.symm.trans ((congrArg (B F) eq).trans bot))

theorem away (v : Proper s) (d : Displays F m s) (reg : Regular F)
    (diff : ¬ Marked.Connected F F.root y) :
    y ≠ F.root ∧ y ≠ T F F.root ∧ y ≠ B F F.root := by
  have root := root_mem v d
  exact ⟨fun eq => diff (eq.symm ▸ .self F.root),
    fun eq => diff (eq.symm ▸ neighbor reg false root),
    fun eq => diff (eq.symm ▸ neighbor reg true root)⟩

end Qwe.Rauzy.Seven
