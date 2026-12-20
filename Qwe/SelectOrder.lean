import Qwe.SelectBasic

/-! Restricting the names preserves strict order and the relative signs
of the two occurrences of each retained name. -/
namespace Qwe.Rauzy.Select

variable {s : State} {i j : Nat} {l : List Nat}

theorem filter_lt {k : Nat → Bool} (hi : k i = true) (hj : k j = true) (r : List Nat) :
    (r.filter k).idxOf i < (r.filter k).idxOf j ↔ r.idxOf i < r.idxOf j := by
  induction r with
  | nil => exact Iff.rfl
  | cons a r ih =>
    by_cases ia : a = i
    · subst a
      by_cases h : i = j
      · subst j; simp
      · simp [hi,List.idxOf_cons,h]
    by_cases ja : a = j
    · subst a; simp [hj,List.idxOf_cons,ia]
    cases h : k a <;> simp [h,List.idxOf_cons,ia,ja,ih]

theorem cut_u (hi : Mem (cut s l) i) (hj : Mem (cut s l) j) :
    U (cut s l) i < U (cut s l) j ↔ U s i < U s j := by
  rw [U,U,names_cut_top]
  exact filter_lt (k := keep s l) (decide_eq_true ((mem_cut ..).mp hi).2)
    (decide_eq_true ((mem_cut ..).mp hj).2) _

theorem cut_v (_v : Proper s) (hi : Mem (cut s l) i) (hj : Mem (cut s l) j) :
    V (cut s l) i < V (cut s l) j ↔ V s i < V s j := by
  rw [V,V,names_cut_bot]
  exact filter_lt (k := keep s l) (decide_eq_true ((mem_cut ..).mp hi).2)
    (decide_eq_true ((mem_cut ..).mp hj).2) _

private theorem retained {k : Nat → Bool} {u : Row}
    (nd : (names u).Nodup) (h : i ∈ names u) (ki : k i = true) :
    signAt (u.filter fun x => k x.name) i = signAt u i := by
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp h
  have nd' : (names (u.filter fun c => k c.name)).Nodup :=
    nd.sublist (List.filter_sublist.map _)
  exact (signAt_mem nd' (List.mem_filter.mpr ⟨hx,ki⟩)).trans (signAt_mem nd hx).symm

theorem cut_neg (v : Proper s) (hi : Mem (cut s l) i) : Neg (cut s l) i ↔ Neg s i := by
  obtain ⟨m,h⟩ := (mem_cut ..).mp hi
  have k : keep s l i = true := decide_eq_true h
  simp only [Neg,Negative.negative,forget,strip,cut,restrictTo,retained v.1.1 m k,
    retained (v.1.2.nodup v.1.1) (v.1.2.mem_iff.mp m) k]

theorem cut_both (v : Proper s) (neg : BothNegative s) (l : List Nat) : BothNegative (cut s l) := by
  change Neg (cut s l) (X (cut s l)) ∧ Neg (cut s l) (Y (cut s l))
  rw [cut_x v,cut_y v]
  have a := (mem_cut s l (X s)).mpr ⟨x_mem v,by simp [kept]⟩
  have b := (mem_cut s l (Y s)).mpr ⟨y_mem v,by simp [kept]⟩
  rw [cut_neg v a,cut_neg v b]
  exact neg

end Qwe.Rauzy.Select
