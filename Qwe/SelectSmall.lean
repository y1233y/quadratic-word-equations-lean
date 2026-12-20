import Qwe.SelectPrefixes
import Qwe.SelectValues

/-! §10.1. Direct assignment for the two heads and the possible third name. -/
namespace Qwe.Rauzy.Select
open scoped Classical
variable {s : State} {i j : Nat}

private theorem only_third (v : Proper s) (small : s.1.length ≤ 3)
    (hi : Other s i) (hj : Other s j) : i = j := by
  apply Classical.byContradiction
  intro diff
  have nd : [i,j,X s,Y s].Nodup := by
    simp [diff,hi.2.1,hi.2.2,hj.2.1,hj.2.2,xy v]
  have le := nd.length_le_of_subset (l₂ := names s.1) (by
    intro z m
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl
    · exact hi.1
    · exact hj.1
    · exact x_mem v
    · exact y_mem v)
  simp [names] at le
  omega

private theorem third_inside (v : Proper s) (small : s.1.length ≤ 3)
    (hi : Other s i) : Left s i ∨ Right s i := by
  apply Classical.byContradiction
  intro h
  have u := u_ne hi.1 (y_mem v) hi.2.2
  have w := v_ne v hi.1 (x_mem v) hi.2.1
  unfold Left Right at h
  have tails := equal_tails_empty v (by
    intro j m
    by_cases x : j = X s
    · rw [x,u_zero v]; omega
    by_cases y : j = Y s
    · rw [y,v_zero v]; omega
    rw [only_third v small ⟨m,x,y⟩ hi]
    omega)
  have := tails i hi.1
  omega

/-- A name in D receives zero. A name in a tail receives −1 there,
and the sign determines its value on the other row. -/
private noncomputable def third (head opposite i : Nat) (inside other neg : Prop) : Int :=
  if i = head then 1 else if i = opposite then -1 else
  if inside then (if other then 0 else if neg then 1 else -1) else -1

private theorem ordered_third (r : Nat → Nat) (h k : Nat) (a : Nat → Int)
    (first : r h = 0) (one : a h = 1) (minus : a k = -1)
    (bounds : ∀ i, -1 ≤ a i ∧ a i ≤ 1)
    (tail : ∀ i, r k < r i → a i = -1)
    (unique : ∀ i, Mem s i → i ≠ h → i ≠ k → ∀ j, Mem s j → j ≠ h → j ≠ k → i = j)
    (mi : Mem s i) (mj : Mem s j) (lt : r i < r j) : a i ≥ a j := by
  by_cases x : i = h
  · rw [x,one]; exact (bounds j).2
  by_cases y : j = k
  · rw [y,minus]; exact (bounds i).1
  by_cases z : i = k
  · rw [z] at lt ⊢
    rw [minus,tail j lt]
    exact Int.le_refl _
  have diff : j ≠ h := by rintro rfl; omega
  exact False.elim ((Nat.ne_of_lt lt) (congrArg r (unique i mi x z j mj diff y)))

theorem small_assignment (v : Proper s) (neg : BothNegative s) (small : s.1.length ≤ 3) :
    conditionA s := by
  let a (i : Nat) := third (X s) (Y s) i (Left s i) (Right s i) (Neg s i)
  let b (i : Nat) := third (Y s) (X s) i (Right s i) (Left s i) (Neg s i)
  have mem := sub_kept (l := names s.1) v (fun _ m => m)
  have up (i) : -1 ≤ a i ∧ a i ≤ 1 := by
    unfold a third; repeat' first | split | omega
  have down (i) : -1 ≤ b i ∧ b i ≤ 1 := by
    unfold b third; repeat' first | split | omega
  have ax : a (X s) = 1 := by simp [a,third]
  have by' : b (Y s) = 1 := by simp [b,third]
  have ay : a (Y s) = -1 := by simp [a,third,(xy v).symm]
  have bx : b (X s) = -1 := by simp [b,third,xy v]
  refine condition (a := a) (b := b) v ⟨ax,by',fun i _ => up i,?_,?_,?_⟩
  · intro i m
    by_cases x : i = X s
    · have hx : Neg s (X s) := neg.1
      simp [x,hx,ax,bx]
    by_cases y : i = Y s
    · have hy : Neg s (Y s) := neg.2
      simp [y,hy,ay,by']
    have inside := third_inside v small (i := i) ⟨mem i m,x,y⟩
    by_cases l : Left s i <;> by_cases r : Right s i <;> by_cases n : Neg s i <;>
      simp [a,b,third,x,y,l,r,n] at inside ⊢
  · intro i m j n lt
    refine ordered_third _ _ _ a (u_zero v) ax ay up ?_ ?_ (mem i m) (mem j n) lt
    · intro z t
      have f : z ≠ X s := by rintro rfl; have := u_zero v; omega
      have g : ¬ Left s z := Nat.not_lt_of_ge (Nat.le_of_lt t)
      simp [a,third,f,g]
    · exact fun _ m x y _ n z w => only_third v small ⟨m,x,y⟩ ⟨n,z,w⟩
  · intro i m j n lt
    refine ordered_third _ _ _ b (v_zero v) by' bx down ?_ ?_ (mem i m) (mem j n) lt
    · intro z t
      have f : z ≠ Y s := by rintro rfl; have := v_zero v; omega
      have g : ¬ Right s z := Nat.not_lt_of_ge (Nat.le_of_lt t)
      simp [b,third,f,g]
    · exact fun _ m y x _ n w z => only_third v small ⟨m,x,y⟩ ⟨n,z,w⟩

end Qwe.Rauzy.Select
