import Qwe.SelectDefs

/-! The two heads and the names retained in a projection. -/
namespace Qwe.Rauzy.Select

variable {s : State} {i j : Nat} {l : List Nat}

theorem heads (v : Proper s) : ∃ u w, names s.1 = X s :: u ∧ names s.2 = Y s :: w ∧ X s ≠ Y s := by
  obtain ⟨x,y,u,w,a,b,h⟩ := v.2.1
  change names s.1 = x::u at a
  change names s.2 = y::w at b
  exact ⟨u,w,by simp [X,Y,a,b,h]⟩

theorem xy (v : Proper s) : X s ≠ Y s := by
  obtain ⟨_,_,_,_,h⟩ := heads v
  exact h

theorem x_mem (v : Proper s) : Mem s (X s) := by
  obtain ⟨_,_,a,_⟩ := heads v
  unfold Mem; rw [a]; exact List.mem_cons_self

theorem y_mem (v : Proper s) : Mem s (Y s) := by
  obtain ⟨_,_,_,b,_⟩ := heads v
  apply v.1.2.mem_iff.mpr
  rw [b]; exact List.mem_cons_self

theorem u_zero (v : Proper s) : U s (X s) = 0 := by
  obtain ⟨_,_,a,_⟩ := heads v
  rw [U,a,List.idxOf_cons_self]

theorem v_zero (v : Proper s) : V s (Y s) = 0 := by
  obtain ⟨_,_,_,b,_⟩ := heads v
  rw [V,b,List.idxOf_cons_self]

theorem idx_ne {r : List Nat} (hi : i ∈ r) (hj : j ∈ r) (diff : i ≠ j) : r.idxOf i ≠ r.idxOf j := by
  intro e
  have a := List.getElem_idxOf (List.idxOf_lt_length_of_mem hi)
  have b := List.getElem_idxOf (List.idxOf_lt_length_of_mem hj)
  simp only [e] at a
  exact diff (a.symm.trans b)

theorem u_ne (hi : Mem s i) (hj : Mem s j) (diff : i ≠ j) : U s i ≠ U s j :=
  idx_ne hi hj diff

theorem v_ne (v : Proper s) (hi : Mem s i) (hj : Mem s j) (diff : i ≠ j) : V s i ≠ V s j :=
  idx_ne (v.1.2.mem_iff.mp hi) (v.1.2.mem_iff.mp hj) diff

theorem names_cut_top (s : State) (l : List Nat) :
    names (cut s l).1 = (names s.1).filter (keep s l) := by unfold names; rw [List.filter_map]; rfl

theorem names_cut_bot (s : State) (l : List Nat) :
    names (cut s l).2 = (names s.2).filter (keep s l) := by unfold names; rw [List.filter_map]; rfl

theorem cut_x (v : Proper s) (l : List Nat) : X (cut s l) = X s := by
  obtain ⟨_,_,a,_⟩ := heads v
  change ((names (cut s l).1).headD 0) = X s
  rw [names_cut_top,a,List.filter_cons,ite_eq_left (show keep s l (X s) = true by simp [keep,kept])]
  rfl

theorem cut_y (v : Proper s) (l : List Nat) : Y (cut s l) = Y s := by
  obtain ⟨_,_,_,b,_⟩ := heads v
  change ((names (cut s l).2).headD 0) = Y s
  rw [names_cut_bot,b,List.filter_cons,ite_eq_left (show keep s l (Y s) = true by simp [keep,kept])]
  rfl

theorem cut_valid (v : Proper s) (l : List Nat) : Valid (cut s l) := by
  rw [Valid,names_cut_top,names_cut_bot]
  exact ⟨List.Pairwise.filter _ v.1.1,v.1.2.filter _⟩

theorem ready (v : Proper s) (l : List Nat) : Plus.Ready (keep s l) s.1 ∧ Plus.Ready (keep s l) s.2 := by
  obtain ⟨_,_,a,b,_⟩ := heads v
  constructor
  · cases e : s.1 with
    | nil => simp only [e] at a; contradiction
    | cons x u => exact ⟨x,u,rfl,by simp [keep,kept,X,e,names]⟩
  · cases e : s.2 with
    | nil => rw [e] at b; contradiction
    | cons y w => exact ⟨y,w,rfl,by simp [keep,kept,Y,e,names]⟩

theorem cut_distinct (v : Proper s) (l : List Nat) : Distinct (cut s l) := by
  obtain ⟨u,w,a,b,ne⟩ := heads v
  refine ⟨X s,Y s,u.filter (keep s l),w.filter (keep s l),?_,?_,ne⟩
  · change names (cut s l).1 = _
    rw [names_cut_top,a,List.filter_cons,ite_eq_left (show keep s l (X s) = true by simp [keep,kept])]
  · change names (cut s l).2 = _
    rw [names_cut_bot,b,List.filter_cons,ite_eq_left (show keep s l (Y s) = true by simp [keep,kept])]

theorem mem_cut (s : State) (l : List Nat) (i : Nat) :
    Mem (cut s l) i ↔ Mem s i ∧ i ∈ kept s l := by
  simp [Mem,names_cut_top,keep]

theorem cut_le (v : Proper s) (l : List Nat) : (cut s l).1.length ≤ l.length + 2 := by
  have incl : names (cut s l).1 ⊆ kept s l := fun i h => ((mem_cut ..).mp h).2
  simpa [names,kept] using (cut_valid v l).1.length_le_of_subset incl

theorem sub_kept (v : Proper s) (sub : ∀ i ∈ l, Mem s i) : ∀ i ∈ kept s l, Mem s i := by
  intro i h
  simp only [kept,List.mem_cons] at h
  rcases h with rfl|rfl|m
  · exact x_mem v
  · exact y_mem v
  · exact sub _ m

theorem cut_size (v : Proper s) (sub : ∀ i ∈ l, Mem s i) (nd : (kept s l).Nodup) :
    (cut s l).1.length = l.length + 2 := by
  have incl : kept s l ⊆ names (cut s l).1 := fun i h => (mem_cut ..).mpr ⟨sub_kept v sub i h,h⟩
  exact Nat.le_antisymm (cut_le v l) (by simpa [names,kept] using nd.length_le_of_subset incl)

end Qwe.Rauzy.Select
