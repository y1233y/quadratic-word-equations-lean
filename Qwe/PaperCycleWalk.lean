import Qwe.PaperDiagramCount

/-! Verify a walk in the union of the two matchings. A single
covering walk certifies a one-cycle display. -/
namespace Qwe.Rauzy.CycleWalk
open Diagram Marked

def follows (F : Frame) : Point → List Point → Bool
  | _, [] => true
  | x, y :: ys => (endpoints (F.top ++ F.bottom)).contains (x,y) && follows F y ys

theorem reached {F : Frame} {x y : Point} {l : List Point}
    (h : follows F x l = true) (m : y ∈ x::l) : Connected F x y := by
  induction l generalizing x with
  | nil => rw [List.mem_singleton.mp m]; exact .self _
  | cons z l ih =>
    rcases List.mem_cons.mp m with rfl|rest
    · exact .self _
    rw [follows,Bool.and_eq_true,List.contains_iff_mem] at h
    obtain ⟨⟨i,j,g⟩,hit,e⟩ := List.mem_map.mp h.1
    change (i,j) = (x,z) at e
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
    exact .trans (.edge hit) (ih h.2 rest)

theorem one {F : Frame} {m : Place} {s : State} (v : Proper s) (d : Displays F m s)
    (r : Regular F) (x : Point) (l : List Point)
    (walk : follows F x l = true) (cover : F.points.all (x::l).contains = true) :
    cycles s = 1 := by
  classical
  rw [Seven.count_classes v d r]
  have sub : classes F ⊆ [Connected F x] := by
    intro c hc
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp (List.mem_eraseDups.mp hc)
    have p := reached walk (List.contains_iff_mem.mp (List.all_eq_true.mp cover _ hy))
    exact List.mem_singleton.mpr ((same_class _ _).mpr p.symm)
  have upper : (classes F).length ≤ 1 := (Seven.classes_nodup F).length_le_of_subset sub
  have root : F.root ∈ F.points :=
    ((auxiliary_support m F.root (show s.1 ≠ [] from Trace.nonempty v.2.1 false)).trans
      (d.top.map Prod.fst)).mem_iff.mp List.mem_cons_self
  have lower := List.length_pos_of_mem (classes_mem _ root)
  omega

end Qwe.Rauzy.CycleWalk
