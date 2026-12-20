import Qwe.SelectPatch
import Qwe.SelectValues

/-! §10.2. Fix a single arm name. Its signed value forces the value of
every positive member of D, independently of the other retained names. -/
namespace Qwe.Rauzy.Select

def Absent (s : State) := ∀ {l}, Special s l → False

def LocalValues (s : State) : Prop :=
  ∀ l : List Nat, (∀ i ∈ l, Inside s i) → l.length ≤ 4 → ∃ a b, Values s l a b

variable {s : State} {l : List Nat} {w i j : Nat} {a b : Nat → Int}

theorem Values.subset {r : List Nat} (h : Values s l a b) (sub : r ⊆ l) : Values s r a b := by
  have lift : kept s r ⊆ kept s l := by
    intro i hi
    simp only [kept,List.mem_cons] at hi ⊢
    exact hi.imp_right (fun q => q.imp_right (fun m => sub m))
  exact ⟨h.top,h.bot,fun k m => h.up k (lift m),fun k m => h.rel k (lift m),
    fun k m t n => h.u k (lift m) t (lift n),fun k m t n => h.v k (lift m) t (lift n)⟩

private noncomputable def armScore (s : State) (w : Nat) : Int := by
  classical
  exact if Neg s w then 1 else -1

private theorem arm_top (v : Proper s) (neg : BothNegative s) (h : Values s l a b)
    (m : w ∈ kept s l) (out : ¬Right s w) : a w = armScore s w := by
  classical
  have suf := h.after_x v neg m out
  by_cases n : Neg s w
  · have := (h.rel _ m).1 n
    rw [armScore,ite_eq_left n]; omega
  · rw [armScore,ite_eq_right n,← (h.rel _ m).2 n,suf]

private theorem arm_bot (v : Proper s) (neg : BothNegative s) (h : Values s l a b)
    (m : w ∈ kept s l) (out : ¬Left s w) : b w = armScore s w := by
  classical
  have suf := h.after_y v neg m out
  by_cases n : Neg s w
  · rw [armScore,ite_eq_left n,(h.rel _ m).1 n,suf]; rfl
  · rw [armScore,ite_eq_right n,(h.rel _ m).2 n,suf]

/-- Except for a finite-check configuration, an arm with value 1 is
later than the positive D-name. An arm with value -1 is earlier. -/
private theorem sandwich {p q : Nat} {z : Int} (diff : p ≠ q)
    (lo : -1 ≤ z ∧ z ≤ 1) (rule : ¬ (Neg s w ↔ p < q))
    (before : p < q → armScore s w ≥ z) (after : q < p → z ≥ armScore s w) :
    z = armScore s w := by
  classical
  by_cases n : Neg s w
  · have gt : q < p := by
      have no : ¬ p < q := fun lt => rule ⟨fun _ => lt,fun _ => n⟩
      omega
    have := after gt
    rw [armScore,ite_eq_left n] at this ⊢
    omega
  · have lt : p < q := by
      apply Classical.byContradiction
      exact fun no => rule ⟨fun h => False.elim (n h),fun h => False.elim (no h)⟩
    have := before lt
    rw [armScore,ite_eq_right n] at this ⊢
    omega

private theorem pinned (v : Proper s) (neg : BothNegative s) (no : Absent s)
    (arm : Arm s w) (h : Values s l a b) (m : w ∈ kept s l) (hi : i ∈ kept s l)
    (d : Both s i) (pos : ¬ Neg s i) : a i = armScore s w := by
  have ne : w ≠ i := by
    intro e
    subst i
    exact arm.2.elim (fun z => z.2 d.2.2) (fun z => z.1 d.2.1)
  have rule : ¬ (Neg s w ↔ Pre s w i) := fun bad => no (.positive arm d pos bad)
  rcases arm.2 with ⟨left,out⟩ | ⟨out,right⟩
  · have score := arm_top v neg h m out
    apply sandwich (u_ne arm.1.1 d.1.1 ne) (h.up _ hi)
      (by simpa [Pre,left] using rule)
    · rw [←score]; exact h.u w m i hi
    · rw [←score]; exact h.u i hi w m
  · have score := arm_bot v neg h m out
    rw [← (h.rel _ hi).2 pos]
    apply sandwich (v_ne v arm.1.1 d.1.1 ne) (h.down _ hi)
      (by simpa [Pre,out] using rule)
    · rw [←score]; exact h.v w m i hi
    · rw [←score]; exact h.v i hi w m

private noncomputable def forced (s : State) (w i : Nat) : Int := by
  classical
  exact if i = X s then 1 else if i = Y s then -1 else
    if Left s i then (if Right s i then armScore s w else armScore s i) else -1

private noncomputable def dual (s : State) (w i : Nat) : Int := by
  classical
  exact if Neg s i then - forced s w i else forced s w i

private theorem agree (v : Proper s) (neg : BothNegative s) (no : Absent s)
    (arm : Arm s w) (h : Values s l a b) (m : w ∈ kept s l)
    (hi : i ∈ kept s l) (mem : Mem s i) (fixed : ¬ Free s i) :
    a i = forced s w i ∧ b i = dual s w i := by
  classical
  have eq : a i = forced s w i := by
    unfold forced
    split
    · subst i; exact h.top
    rename_i ne
    split
    · subst i; exact h.y_value neg
    rename_i ny
    split
    · rename_i lt
      split
      · rename_i rt
        have d : Both s i := ⟨⟨mem,ne,ny⟩,lt,rt⟩
        exact pinned v neg no arm h m hi d (fun n => fixed ⟨d,n⟩)
      · exact arm_top v neg h hi (by assumption)
    · exact h.after_y v neg hi (by assumption)
  refine ⟨eq,?_⟩
  rw [dual,←eq]
  split
  · exact (h.rel _ hi).1 (by assumption)
  · exact (h.rel _ hi).2 (by assumption)

theorem patches (v : Proper s) (neg : BothNegative s) (no : Absent s) (arm : Arm s w)
    (all : LocalValues s) : Nonempty (Patches s) := by
  refine ⟨forced s w,dual s w,?_,?_⟩
  · intro i j a b lt
    have ne : i ≠ j := by rintro rfl; omega
    have diff := v_ne v a.1.1.1 b.1.1.1 ne
    apply Classical.byContradiction
    intro bad
    exact no (.same arm a.1 b.1 ne a.2 b.2
      (fun edge => edge ⟨fun _ => by omega,fun _ => lt⟩))
  · intro l inside len
    have sub : ∀ i ∈ w::l, Inside s i := by
      intro i hi
      rcases List.mem_cons.mp hi with rfl | e
      · refine ⟨arm.1.1,fun out => ?_⟩
        exact arm.2.elim (fun h => out.2.1 h.1) (fun h => out.2.2 h.2)
      · exact inside _ e
    obtain ⟨a,b,h⟩ := all (w::l) sub (by simp; omega)
    refine ⟨a,b,h.subset (List.subset_cons_of_subset _ (List.Subset.refl _)),?_⟩
    intro i hi fixed
    have hi' : i ∈ kept s (w::l) := by
      simp [kept] at hi ⊢
      grind
    exact agree v neg no arm h (by simp [kept]) hi'
      (sub_kept v (fun j m => (inside j m).1) i hi) fixed

end Qwe.Rauzy.Select
