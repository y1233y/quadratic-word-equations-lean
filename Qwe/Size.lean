import Qwe.Layout
import Qwe.Inputs

/-! Balance and size of the dual equations (§4.2). Only variable slots
contribute variable tokens. A fixed slot has length zero. -/

namespace Qwe.Dual

variable {r : Rows} {cs : List CTag} {xs : List Nat} {bs : Selections} {p : Paired}

private def varName : Sym → Option Nat
  | .var i => some i
  | .con _ => none

private theorem variable_count (w : Word) (i : Nat) :
    occ i w = (w.filterMap varName).count i := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    cases a <;> simp [occ,varName,List.filterMap_cons,List.count_cons,ih,Nat.add_comm]

private theorem reading_line (a c : Occ) (t : Line) :
    (((encode t).map Prod.fst).filterMap varName = (faces a c t).filterMap Prod.fst) ∧
    ((encode t).length = (names t).length + ((faces a c t).filterMap Prod.fst).length) := by
  induction t generalizing a with
  | last s =>
    rcases s with ⟨_ | _,d⟩ <;> exact ⟨rfl,rfl⟩
  | step s x t ih =>
    rcases x with ⟨x,d⟩
    obtain ⟨vars,size⟩ := ih (.inr (x,!d))
    rcases s with ⟨_ | _,e⟩ <;>
      simp [encode,slotRow,names,faces,face,varName,List.filterMap_cons,vars,size] <;> omega

private theorem reading_rows (rs : List Reading) :
    (((rs.flatMap Reading.row).map Prod.fst).filterMap varName =
      (rs.flatMap Reading.faces).filterMap Prod.fst) ∧
    ((rs.flatMap Reading.row).length = (rs.flatMap Reading.names).length +
      ((rs.flatMap Reading.faces).filterMap Prod.fst).length) := by
  induction rs with
  | nil => exact ⟨rfl,rfl⟩
  | cons q rs ih =>
    have one : (((q.row.map Prod.fst).filterMap varName = q.faces.filterMap Prod.fst) ∧
      (q.row.length = q.names.length + (q.faces.filterMap Prod.fst).length)) :=
        reading_line _ _ _
    simp only [List.flatMap_cons,List.map_append,List.filterMap_append,List.length_append,
      ih.1,ih.2,one.1,one.2]
    exact ⟨trivial,by omega⟩


private theorem variable_slots (h : Layout r cs xs bs p) (b : Bool) :
    (((side b p).flatMap Reading.faces).filterMap Prod.fst).Perm (bs.map Prod.fst) := by
  have eq : (surround b r bs).filterMap Prod.fst = bs.map Prod.fst := by
    have noneFixed : (fixed b r).filterMap Prod.fst = [] := by
      rw [List.filterMap_eq_nil_iff]
      intro a hm
      obtain ⟨_,_,rfl⟩ := List.mem_map.mp hm
      rfl
    rw [surround,List.filterMap_append,noneFixed,List.nil_append]
    simp [List.filterMap_map,Function.comp_def]
  rw [← eq]
  exact (h.faces b).filterMap Prod.fst

private theorem side_count (h : Layout r cs xs bs p) (b : Bool) (i : Nat) :
    occ i (((side b p).flatMap Reading.row).map Prod.fst) = (bs.map Prod.fst).count i := by
  rw [variable_count,(reading_rows _).1]
  exact (variable_slots h b).count_eq i

theorem Layout.balanced (h : Layout r cs xs bs p) : Signed.Balanced (equations p) := by
  intro i
  have l := side_count h false i
  have r' := side_count h true i
  have small := List.nodup_iff_count.mp h.uniq i
  simp only [side,List.flatMap_map, Bool.false_eq_true, ite_false,ite_true] at l r'
  simp only [equations,List.flatMap_map,Prod.map]
  omega


private theorem side_length (h : Layout r cs xs bs p) (b : Bool) :
    ((side b p).flatMap Reading.row).length = xs.length + bs.length := by
  rw [(reading_rows _).2,(h.names b).length_eq,(variable_slots h b).length_eq,List.length_map]

private theorem total_length (p : Paired) :
    Signed.size (equations p) = p.length + ((side false p).flatMap Reading.row).length +
      ((side true p).flatMap Reading.row).length := by
  induction p with
  | nil => rfl
  | cons a p ih =>
    simp only [Signed.size,equations,side,List.map_cons,List.sum_cons,List.flatMap_cons,
      List.length_cons,List.length_append,Prod.map,Bool.false_eq_true,ite_false,ite_true] at ih ⊢
    omega

theorem Layout.size (h : Layout r cs xs bs p) :
    Signed.size (equations p) = p.length + 2 * (xs.length + bs.length) := by
  rw [total_length,side_length h,side_length h]
  omega

private theorem pairs {X Y : Type} (l : List X) (f g : X → Y) :
    (l.flatMap (fun x => [f x,g x])).length = 2 * l.length := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    rw [List.flatMap_cons,List.length_append,List.length_cons,ih]
    simp
    omega

theorem Layout.ends_length (h : Layout r cs xs bs p) : cs.length = 2 * p.length := by
  have e := (h.ends false).length_eq
  unfold Reading.ends at e
  rw [pairs _ Reading.l Reading.r, side,List.length_map] at e
  exact e.symm

theorem Layout.joints_length (h : Layout r cs xs bs p) : (joints r).length = 2 * bs.length := by
  have e := h.exactJ.length_eq
  rw [pairs bs (fun x => x.2.1) (fun x => x.2.2)] at e
  exact e.symm

theorem marks_length
    (mk : (marks r).Perm (cs.map Sum.inl ++
      xs.flatMap (fun x => [Sum.inr (x,false), Sum.inr (x,true)]))) :
    (marks r).length = cs.length + 2 * xs.length := by
  rw [mk.length_eq,List.length_append,List.length_map,
    pairs xs (fun x => Sum.inr (x,false)) (fun x => Sum.inr (x,true))]

private theorem joints_le (r : Rows) : (joints r).length ≤ (marks r).length := by
  induction r with
  | nil => exact .refl
  | cons a r ih =>
    simp only [joints,marks,seams,List.flatMap_cons,List.length_append,List.length_zip] at ih ⊢
    omega


/-- A bound that does not require the rows to be nonempty. -/
theorem layout_size
    (mk : (marks r).Perm (cs.map Sum.inl ++
      xs.flatMap (fun x => [Sum.inr (x,false), Sum.inr (x,true)])))
    (h : Layout r cs xs bs p) :
    Signed.Balanced (equations p) ∧ Signed.size (equations p) + cs.length / 2 ≤
      2 * (marks r).length ∧ p.length = cs.length / 2 := by
  have a := marks_length mk
  have e := h.ends_length
  have s := h.size
  have j := h.joints_length
  have l := joints_le r
  exact ⟨h.balanced,by omega,by omega⟩

private theorem joints_exact (rows : ∀ e ∈ r, e.1 ≠ [] ∧ e.2 ≠ []) :
    (joints r).length + 2 * r.length = (marks r).length := by
  induction r with
  | nil => rfl
  | cons e r ih =>
    obtain ⟨a,c⟩ := rows e (List.mem_cons_self ..)
    have ha := List.length_pos_iff.mpr a
    have hc := List.length_pos_iff.mpr c
    have h := ih (fun _ m => rows _ (List.mem_cons_of_mem _ m))
    simp only [joints,marks,seams,List.flatMap_cons,List.length_append,List.length_zip,
      List.length_tail, List.length_cons] at h ⊢
    omega

/-- The exact count in §4.2, in additive form to avoid truncated subtraction. -/
theorem layout_size_exact
    (mk : (marks r).Perm (cs.map Sum.inl ++
      xs.flatMap (fun x => [Sum.inr (x,false), Sum.inr (x,true)])))
    (h : Layout r cs xs bs p) (rows : ∀ e ∈ r, e.1 ≠ [] ∧ e.2 ≠ []) :
    Signed.size (equations p) + 2 * r.length = 4 * xs.length + 3 * p.length := by
  have a := marks_length mk
  have e := h.ends_length
  have s := h.size
  have j := h.joints_length
  have l := joints_exact rows
  omega

end Qwe.Dual
