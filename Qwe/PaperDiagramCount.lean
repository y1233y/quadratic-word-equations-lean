import Qwe.Marked
import Qwe.PaperReconstructIso

/-! §6.1. A point isomorphism sends a connected component to a
connected component. Count the images directly. -/
namespace Qwe.Rauzy.Seven
open Diagram Marked
variable {s t : State} {F G : Frame} {m n : Place}

theorem classes_nodup (F : Frame) : (classes F).Nodup := by
  classical
  suffices ∀ u : List (Point → Prop), u.eraseDups.Nodup from this _
  intro u
  induction j : u.length using Nat.strongRecOn generalizing u with
  | ind j ih =>
    cases u with
    | nil => exact .nil
    | cons x u =>
      rw [List.eraseDups_cons,List.nodup_cons]
      refine ⟨?_,ih _ ?_ _ rfl⟩
      · intro h
        have ne := (List.mem_filter.mp (List.mem_eraseDups.mp h)).2
        simp at ne
      · have bound := List.length_filter_le (fun a => !(a == x)) u
        simp at j
        omega

theorem components_image {f : Point → Point}
    (sur : ∀ y ∈ G.points, ∃ x ∈ F.points, f x = y)
    (edge : ∀ {x y g}, (x,y,g) ∈ F.top ++ F.bottom → Connected G (f x) (f y)) :
    (classes G).length ≤ (classes F).length := by
  classical
  have send {x y} (c : Connected F x y) : Connected G (f x) (f y) := by
    induction c with
    | self => exact .self _
    | edge h => exact edge h
    | symm _ ih => exact ih.symm
    | trans _ _ ih jh => exact ih.trans jh
  let pick := fun p : Point → Prop => Classical.epsilon p
  let image := fun p => Connected G (f (pick p))
  have sub : classes G ⊆ (classes F).map image := by
    intro p hp
    obtain ⟨y,h,rfl⟩ := List.mem_map.mp (List.mem_eraseDups.mp hp)
    obtain ⟨x,hx,rfl⟩ := sur _ h
    have same : Connected F x (pick (Connected F x)) :=
      Classical.epsilon_spec (show ∃ z, Connected F x z from ⟨x,.self x⟩)
    exact List.mem_map.mpr ⟨_,classes_mem x hx,(same_class _ _).mpr (send same).symm⟩
  simpa using (classes_nodup G).length_le_of_subset sub

theorem bare_count (p : Trace.Good F m s) (q : Trace.Good G n t) (e : Bare s t) :
    (classes G).length ≤ (classes F).length := by
  obtain ⟨f,a⟩ := Reconstruct.of_bare p q e
  apply components_image (f := f) (fun _ hy => List.mem_map.mp (a.bij.mem_iff.mpr hy))
  intro x y g h
  have step (b : Bool) (z : (x,y,g) ∈ F.row b) : Connected G (f x) (f y) := by
    have hz : (f x,f y) ∈ endpoints (G.row b) := (a.edges b).mem_iff.mp
      (List.mem_map.mpr ⟨(x,y),List.mem_map.mpr ⟨(x,y,g),z,rfl⟩,rfl⟩)
    obtain ⟨⟨i,j,w⟩,k,r⟩ := List.mem_map.mp hz
    change (i,j) = (f x,f y) at r
    cases r
    apply Connected.edge (g := w)
    cases b
    · exact List.mem_append_left _ k
    · exact List.mem_append_right _ k
  exact (List.mem_append.mp h).elim (step false) (step true)

theorem bare_cycles (v : Proper s) (w : Proper t) (e : Bare s t) : cycles s = cycles t := by
  obtain ⟨r,_,m,d⟩ := frame_ok v.1 v.2.1
  obtain ⟨u,_,n,h⟩ := frame_ok w.1 w.2.1
  have x : Trace.Good (frame s) m s := ⟨r,d,v.1,v.2.1⟩
  have y : Trace.Good (frame t) n t := ⟨u,h,w.1,w.2.1⟩
  exact Nat.le_antisymm (bare_count y x (Equivalent.symm e)) (bare_count x y e)

theorem count_classes (v : Proper s) (d : Displays F m s) (reg : Regular F) :
    Marked.cycles s = (Marked.classes F).length := by
  obtain ⟨r,_,n,e⟩ := frame_ok v.1 v.2.1
  have x : Trace.Good (frame s) n s := ⟨r,e,v.1,v.2.1⟩
  have y : Trace.Good F m s := ⟨reg,d,v.1,v.2.1⟩
  have b : Bare s s := Equivalent.refl _
  exact Nat.le_antisymm (bare_count y x b) (bare_count x y b)

theorem swap_cycles (v : Proper s) (w : Proper s.swap) : cycles s.swap = cycles s := by
  obtain ⟨r,_,m,d⟩ := frame_ok v.1 v.2.1
  rw [count_classes w d.swap ⟨r.bottom,r.top,r.shared.symm⟩,count_classes v d r]
  apply Nat.le_antisymm
  · apply components_image (F := frame s) (G := (frame s).swap) (f := id) (fun y hy => ⟨y,r.shared.mem_iff.mpr hy,rfl⟩)
    intro x y g h
    exact .edge ((List.perm_append_comm).mem_iff.mp h)
  · apply components_image (F := (frame s).swap) (G := frame s) (f := id) (fun y hy => ⟨y,r.shared.mem_iff.mp hy,rfl⟩)
    intro x y g h
    exact .edge ((List.perm_append_comm).mem_iff.mp h)

end Qwe.Rauzy.Seven
