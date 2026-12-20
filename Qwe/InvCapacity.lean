import Std

/-! Counting bit assignments on a finite list of coordinates. -/
namespace Qwe.Rauzy.Inversion

variable {α β : Type}

private noncomputable def assignments (l : List α) : List (α → Bool) := by
  classical
  exact l.foldr (fun a rest =>
    rest.map (fun f x => if x = a then false else f x) ++
    rest.map (fun f x => if x = a then true else f x)) [fun _ => false]

private theorem count (l : List α) : (assignments l).length = 2^l.length := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    unfold assignments at *
    rw [List.foldr_cons,List.length_append,List.length_map,List.length_map,ih,
      List.length_cons,Nat.pow_succ,Nat.mul_two]

private theorem represent (l : List α) (f : α → Bool) :
    ∃ g ∈ assignments l, ∀ i ∈ l, g i = f i := by
  classical
  induction l with
  | nil => exact ⟨_,List.mem_cons_self,by simp⟩
  | cons a l ih =>
    obtain ⟨g,m,h⟩ := ih
    refine ⟨fun x => if x = a then f a else g x,?_,?_⟩
    · unfold assignments
      rw [List.foldr_cons]
      cases f a
      · exact List.mem_append_left _ (List.mem_map_of_mem m)
      · exact List.mem_append_right _ (List.mem_map_of_mem m)
    · intro i hi
      by_cases eq : i = a
      · simp [eq]
      · simpa only [ite_eq_right eq] using h i ((List.mem_cons.mp hi).resolve_left eq)

private theorem different (l : List α) (nd : l.Nodup) :
    ((assignments l).map (fun f => l.map f)).Nodup := by
  classical
  induction l with
  | nil => exact List.nodup_cons.mpr ⟨by simp,.nil⟩
  | cons a l ih =>
    obtain ⟨off,tail⟩ := List.nodup_cons.mp nd
    let rows := (assignments l).map (fun f => l.map f)
    have side (b : Bool) :
        ((assignments l).map (fun f x => if x = a then b else f x)).map
          (fun f => (a::l).map f) = rows.map (List.cons b) := by
      unfold rows
      rw [List.map_map,List.map_map]
      apply List.map_congr_left
      intro f _
      simp only [Function.comp_apply,List.map_cons,ite_true]
      exact congrArg (List.cons b) (List.map_congr_left fun i hi =>
        ite_eq_right (show i ≠ a by rintro rfl; contradiction))
    have unique (b : Bool) : (rows.map (List.cons b)).Nodup :=
      List.Pairwise.map _ (fun _ _ ne eq => ne (List.cons.inj eq).2) (ih tail)
    unfold assignments
    rw [List.foldr_cons,List.map_append]
    change (((assignments l).map _).map _ ++ ((assignments l).map _).map _).Nodup
    rw [side,side]
    refine List.nodup_append.mpr ⟨unique _,unique _,?_⟩
    intro x hx y hy
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp hx
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp hy
    simp

theorem capacity {u : List α} {v : List β} (nd : u.Nodup) (decode : (β → Bool) → α → Bool)
    (ext : ∀ y w, (∀ i ∈ v, y i = w i) → ∀ j ∈ u, decode y j = decode w j)
    (onto : ∀ x : α → Bool, ∃ y : β → Bool, ∀ j ∈ u, decode y j = x j) :
    u.length ≤ v.length := by
  have sub : ((assignments u).map fun f => u.map f) ⊆
      ((assignments v).map fun g => u.map (decode g)) := by
    intro w hw
    obtain ⟨f,_,rfl⟩ := List.mem_map.mp hw
    obtain ⟨y,h⟩ := onto f
    obtain ⟨g,m,k⟩ := represent v y
    exact List.mem_map.mpr ⟨g,m,List.map_congr_left fun j hj =>
      (ext g y k j hj).trans (h j hj)⟩
  have le := (different u nd).length_le_of_subset sub
  rw [List.length_map,List.length_map,count,count] at le
  exact Nat.le_of_not_gt fun gt => Nat.not_lt_of_ge le (Nat.pow_lt_pow_right (by decide) gt)

end Qwe.Rauzy.Inversion
