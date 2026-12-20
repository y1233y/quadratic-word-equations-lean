import Qwe.Entry

/-! Appendix A.3. The two cuts describe exactly the labelings
in condition A when both heads are negative. -/
namespace Qwe.Entry
open Local

private theorem threshold {f : Nat → Int} {n : Nat} {a : Int} (one : a ≤ f 1)
    (pos : 1 ≤ n) (mono : ∀ i j, 1 ≤ i → i ≤ j → j ≤ n → f i ≥ f j) :
    ∃ k, 1 ≤ k ∧ k ≤ n ∧ ∀ i, 1 ≤ i → i ≤ n → (a ≤ f i ↔ i ≤ k) := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases big : a ≤ f (n+1)
    · exact ⟨n+1,pos,Nat.le_refl _,fun i l h =>
        ⟨fun _ => h,fun _ => Int.le_trans big (mono i _ l h (Nat.le_refl _))⟩⟩
    have hn : 1 ≤ n := by
      apply Classical.byContradiction
      intro t
      have : n = 0 := by omega
      subst n
      exact big one
    obtain ⟨k,l,h,cut⟩ := ih hn (fun i j p q r => mono i j p q (by omega))
    refine ⟨k,l,by omega,?_⟩
    intro i lo hi
    by_cases endp : i = n+1
    · subst i; omega
    exact cut i lo (by omega)

private theorem sufficient {l : List Int} (ok : l.Pairwise (· ≥ ·)) : decreasing l = true := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    cases xs with
    | nil => rfl
    | cons y ys =>
      obtain ⟨before,tail⟩ := List.pairwise_cons.mp ok
      rw [decreasing,Bool.and_eq_true]
      exact ⟨decide_eq_true (before y List.mem_cons_self),ih tail⟩

private theorem range {j n : Nat} : j ∈ indices n ↔ 1 ≤ j ∧ j ≤ n := by
  simp only [indices,List.mem_map,List.mem_range]
  constructor
  · rintro ⟨i,h,rfl⟩; omega
  · exact fun h => ⟨j-1,by omega,by omega⟩

theorem cuts_iff {p : Row} {n : Nat} (perm : (p.map Int.natAbs).Perm (indices n))
    (neg : p.headD 0 < 0) : hasA p = true ↔ ConditionA p := by
  refine ⟨cuts_witness neg,?_⟩
  rintro ⟨f,bounds,one,first,mono,down⟩
  have hn : p.length = n := by simpa [indices] using perm.length_eq
  have ran (x : Int) (h : x ∈ p) : 1 ≤ x.natAbs ∧ x.natAbs ≤ p.length :=
    hn.symm ▸ range.mp (perm.mem_iff.mp (List.mem_map_of_mem h))
  have mem : p.headD 0 ∈ p := by
    cases p
    · exact False.elim (by simp at neg)
    · exact List.mem_cons_self
  obtain ⟨lo,hi⟩ := ran _ mem
  simp only [evaluate,neg,↓reduceIte] at first
  obtain ⟨i,il,ih,ic⟩ := threshold (a := 1) (by omega) (by omega) mono
  obtain ⟨j,jl,jh,jc⟩ := threshold (a := 0) (by omega) (by omega) mono
  have ij := (jc i il ih).mp (Int.le_trans (by decide : (0:Int) ≤ 1)
    ((ic i il ih).mpr (Nat.le_refl _)))
  have last := jc _ lo hi
  have top : j < firstName p := by unfold firstName; omega
  refine List.any_eq_true.mpr ⟨j,range.mpr ⟨jl,by omega⟩,List.any_eq_true.mpr
    ⟨i,range.mpr ⟨il,ij⟩,?_⟩⟩
  have eq : p.map (value i j) = p.map (evaluate f) := by
    apply List.map_congr_left
    intro x hx
    obtain ⟨low,high⟩ := ran x hx
    have h₁ := ic _ low high
    have h₀ := jc _ low high
    have b := bounds x.natAbs
    have val : (if x.natAbs ≤ i then (1 : Int) else if x.natAbs ≤ j then 0 else -1) =
        f x.natAbs := by split <;> (try split) <;> omega
    simp only [value,evaluate,val]
  rw [eq]
  exact sufficient down

end Qwe.Entry
