import Qwe.SelectPinned
import Qwe.SelectGraph
import Qwe.SelectExtend

/-! Completing the global witness. In the absence of an arm every
non-head lies between the opposite heads and can be given value 0.
Otherwise the outer names can all be given value -1 on both rows. -/
namespace Qwe.Rauzy.Select

variable {s : State} {a b : Nat → Int} {i j : Nat}

private def simple (x y i : Nat) : Int :=
  if i = x then 1 else if i = y then -1 else 0

private theorem ordered {x y : Nat} {r : Nat → Nat} (lt : r i < r j)
    (first : r x = 0) (last : r j ≤ r y) : simple x y i ≥ simple x y j := by
  have nx : j ≠ x := by rintro rfl; omega
  have ny : i ≠ y := by rintro rfl; omega
  unfold simple
  rw [ite_eq_right nx]
  split <;> split <;> (try split) <;> omega

theorem ends_of_no_arm (v : Proper s) (empty : ¬ ∃ w, Arm s w) :
    ∀ i, Mem s i → U s i ≤ U s (Y s) ∧ V s i ≤ V s (X s) := by
  apply equal_tails_empty v
  intro i m
  by_cases x : i = X s
  · rw [x,u_zero v]
    omega
  by_cases y : i = Y s
  · rw [y,v_zero v]
    omega
  have h : ¬ ((Left s i ∧ ¬ Right s i) ∨ (¬ Left s i ∧ Right s i)) :=
    fun t => empty ⟨i,⟨m,x,y⟩,t⟩
  have := u_ne m (y_mem v) y
  have := v_ne v m (x_mem v) x
  unfold Left Right at h
  omega

private theorem no_arm (v : Proper s) (neg : BothNegative s)
    (empty : ¬ ∃ w, Arm s w) : conditionA s := by
  have ends := ends_of_no_arm v empty
  have mem := sub_kept (l := names s.1) v (fun _ h => h)
  refine condition (a := simple (X s) (Y s)) (b := simple (Y s) (X s)) v
    ⟨by simp [simple],by simp [simple],?_,?_,?_,?_⟩
  · intro i _
    unfold simple; split <;> (try split) <;> omega
  · intro i _
    by_cases x : i = X s
    · subst i
      have n : Neg s (X s) := neg.1
      simp [simple,xy v,n]
    by_cases y : i = Y s
    · subst i
      have n : Neg s (Y s) := neg.2
      simp [simple,x,n]
    simp [simple,x,y]
  · exact fun _ _ j hj lt => ordered lt (u_zero v) (ends _ (mem j hj)).1
  · exact fun _ _ j hj lt => ordered lt (v_zero v) (ends _ (mem j hj)).2

private noncomputable def fill (s : State) (a : Nat → Int) (i : Nat) : Int := by
  classical
  exact if Outer s i then -1 else a i

private theorem inner {i : Nat} (hi : Mem s i) (out : ¬ Outer s i) :
    i ∈ kept s (interior s) :=
  List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (mem_interior.mpr ⟨hi,out⟩))

theorem fill_outer (v : Proper s) (neg : BothNegative s) (no : Absent s)
    (h : Values s (interior s) a b) : conditionA s := by
  classical
  have mem := sub_kept (l := names s.1) v (fun _ h => h)
  refine condition (a := fill s a) (b := fill s b) v ⟨?_,?_,?_,?_,?_,?_⟩
  · rw [fill,ite_eq_right (show ¬Outer s (X s) from fun bad => bad.1.2.1 rfl)]
    exact h.top
  · rw [fill,ite_eq_right (show ¬Outer s (Y s) from fun bad => bad.1.2.2 rfl)]
    exact h.bot
  · intro i hi
    rw [fill]
    split
    · decide
    · exact h.up _ (inner (mem _ hi) (by assumption))
  · intro i hi
    by_cases out : Outer s i
    · simp [fill,out,(outer_good v no out).1]
    · simpa only [fill,ite_eq_right out] using h.rel _ (inner (mem _ hi) out)
  · intro i hi j hj lt
    by_cases oi : Outer s i
    · by_cases oj : Outer s j
      · simp [fill,oi,oj]
      have suf : ¬ Left s j := fun l => oi.2.1 (Nat.lt_trans lt l)
      simp [fill,oi,oj,h.after_y v neg (inner (mem _ hj) oj) suf]
    have mi := inner (mem _ hi) oi
    by_cases oj : Outer s j
    · simpa only [fill,ite_eq_left oj,ite_eq_right oi] using (h.up _ mi).1
    · simpa only [fill,ite_eq_right oi,ite_eq_right oj] using h.u _ mi _ (inner (mem _ hj) oj) lt
  · intro i hi j hj lt
    by_cases oi : Outer s i
    · by_cases oj : Outer s j
      · simp [fill,oi,oj]
      have suf : ¬ Right s j := fun l => oi.2.2 (Nat.lt_trans lt l)
      simp [fill,oi,oj,h.after_x v neg (inner (mem _ hj) oj) suf]
    have mi := inner (mem _ hi) oi
    by_cases oj : Outer s j
    · simpa only [fill,ite_eq_left oj,ite_eq_right oi] using (h.down _ mi).1
    · simpa only [fill,ite_eq_right oi,ite_eq_right oj] using h.v _ mi _ (inner (mem _ hj) oj) lt

theorem assemble (v : Proper s) (neg : BothNegative s) (no : Absent s)
    (all : LocalValues s) : conditionA s := by
  by_cases arm : ∃ w, Arm s w
  · obtain ⟨w,hw⟩ := arm
    obtain ⟨p⟩ := patches v neg no hw all
    obtain ⟨_,_,h⟩ := extend v p
    exact fill_outer v neg no h
  · exact no_arm v neg arm

end Qwe.Rauzy.Select
