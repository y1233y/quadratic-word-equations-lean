import Qwe.SelectGraphArms
import Qwe.SelectPrefixes

/-! Connectivity certificates for the projections of §10.2. The
relative orders are tested on the original rows and transported
through restriction before using the graph criterion. -/
namespace Qwe.Rauzy.Select
variable {s : State} {i j : Nat} {l : List Nat}

theorem edge_cut (v : Proper s) (hi : Mem (cut s l) i) (hj : Mem (cut s l) j) :
    Edge (cut s l) i j ↔ Edge s i j := by
  unfold Edge
  rw [cut_u hi hj,cut_v v hi hj]

private theorem sufficient (v : Proper s) (sub : ∀ i ∈ l, Mem s i)
    (cover : ∀ P : Nat → Prop, (∀ i ∈ l, Inside s i → P i) →
      (∀ i ∈ l, ∀ j ∈ l, Edge s i j → P i → P j) → ∀ i ∈ l, P i) :
    Irred (cut s l) := by
  apply Connected.irred _ (cut_valid v l)
  intro P a close
  rw [cut_x v] at a
  have mx : Mem (cut s l) (X s) := (mem_cut ..).mpr ⟨x_mem v,List.mem_cons_self⟩
  have my : Mem (cut s l) (Y s) :=
    (mem_cut ..).mpr ⟨y_mem v,List.mem_cons_of_mem _ List.mem_cons_self⟩
  have b := close mx my ((edge_cut v mx my).mpr (heads_edge v)) a
  have ml (i : Nat) (hi : i ∈ l) : Mem (cut s l) i :=
    (mem_cut ..).mpr ⟨sub i hi,List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hi)⟩
  have inner (i : Nat) (hi : i ∈ l) (inside : Inside s i) : P i := by
    rcases near_head v inside with rfl | rfl | ex | ey
    · exact a
    · exact b
    · exact close mx (ml i hi) ((edge_cut v mx (ml i hi)).mpr ex) a
    · exact close my (ml i hi) ((edge_cut v my (ml i hi)).mpr ey) b
  have all := cover P inner (fun i hi j hj e =>
    close (ml i hi) (ml j hj) ((edge_cut v (ml i hi) (ml j hj)).mpr e))
  intro i mi
  have hit := ((mem_cut ..).mp mi).2
  simp only [kept,List.mem_cons] at hit
  rcases hit with rfl | rfl | h
  · exact a
  · exact b
  · exact all i h

theorem inner_irred (v : Proper s) (h : ∀ i ∈ l, Inside s i) : Irred (cut s l) :=
  by
    have heads : Irred (cut s []) := by
      intro k pos lt eq
      have le : (cut s []).1.length ≤ 2 := cut_le v []
      have one : k = 1 := by omega
      obtain ⟨x,y,u,w,a,b,ne⟩ := cut_distinct v []
      change names (cut s []).1 = x :: u at a
      change names (cut s []).2 = y :: w at b
      simp [one,a,b,ne] at eq
    exact restore_irred v (List.nil_subset _) heads (fun i m _ => h i m)

/-- For the tests of §10.2 each retained non-head meets a head.
This is a different criterion from restricting a common prefix in §8. -/
theorem inner_connected (v : Proper s) (h : ∀ i ∈ l, Inside s i) : Irred (cut s l) :=
  sufficient v (fun i m => (h i m).1) (fun _ inner _ i m => inner i m (h i m))

theorem special_irred (v : Proper s) (h : Special s l) : Irred (cut s l) := by
  cases h with
  | @outerNeg w z arm outer e _ =>
    apply sufficient v
    · intro i m
      simp only [List.mem_cons,List.not_mem_nil,or_false] at m
      rcases m with rfl | rfl
      · exact arm.1.1
      · exact outer.1.1
    · intro P inside step
      have pw := inside w (by simp) (inside_arm arm)
      have pz := step w (by simp) z (by simp) e pw
      simp [pw,pz]
  | @outerPair w z t arm out out' e f _ =>
    apply sufficient v
    · intro i m
      simp only [List.mem_cons,List.not_mem_nil,or_false] at m
      rcases m with rfl | rfl | rfl
      · exact arm.1.1
      · exact out.1.1
      · exact out'.1.1
    · intro P inside step
      have pw := inside w (by simp) (inside_arm arm)
      have pz := step w (by simp) z (by simp) f pw
      have pt := step z (by simp) t (by simp) e pz
      simp [pw,pz,pt]
  | same arm b c _ _ _ _ =>
    apply inner_connected v
    simp [inside_arm arm,inside_both b,inside_both c]
  | positive arm b _ _ =>
    apply inner_connected v
    simp [inside_arm arm,inside_both b]

end Qwe.Rauzy.Select
