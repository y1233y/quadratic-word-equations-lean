import Qwe.PositiveNumber
import Qwe.SelectOrder

/-! A prescribed interior name can be made first in the top middle
row unless its successor in the bottom row is the old top middle head.
It suffices to keep that name, its bottom successor, the top middle
head and four witnesses for the six-name pattern. -/
namespace Qwe.Rauzy.Plain
variable {x y k p q i j : Nat} {u v w z a b c d r s t : Row}

theorem after_filter (keep : Nat → Bool) (hx : keep x = true)
    (succ : ∀ i, after x b = some i → keep i = true) : after x (b.filter keep) = after x b := by
  induction b with
  | nil => rfl
  | cons i b ih =>
    by_cases eq : i = x
    · subst i
      cases b with
      | nil => simp [after,hx]
      | cons j b =>
        have hj := succ j (by simp [after])
        simp [after,hx,hj]
    · have same : after x (i::b) = after x b := by rw [after,ite_eq_right eq]
      rw [same] at succ ⊢
      by_cases hi : keep i = true
      · simp [hi,after,eq,ih succ]
      · simp [hi,ih succ]

theorem pick_first (h : Basic (y::a) b) (pattern : Pattern.Six (y::a) b)
    (mx : x ∈ y::a) (free : after x b ≠ some y) (p q : Nat) :
    ∃ c d, Walk 16 (p::((y::a) ++ [q])) (q::(b ++ [p])) (p::x::(c ++ [q])) (q::(d ++ [p])) := by
  obtain ⟨i,m,⟨j,mj,hi⟩,l,ml,o,mo,u,v,n⟩ := pattern
  let names := [i,j,l,o,x,y,(after x b).getD 0]
  let keep := fun z => decide (z ∈ names)
  have yes (z : Nat) (mem : z ∈ names) : keep z = true := decide_eq_true mem
  have ki := yes i (by simp [names])
  have kj := yes j (by simp [names])
  have kl := yes l (by simp [names])
  have ko := yes o (by simp [names])
  have kx := yes x (by simp [names])
  have ky := yes y (by simp [names])
  have post := after_filter keep kx (b := b) (fun i e => yes i (by simp [names,e]))
  have same (r s : Nat) (a₁ : keep r = true) (b₁ : keep s = true) :
      Pattern.Same ((y::a).filter keep) (b.filter keep) r s ↔ Pattern.Same (y::a) b r s := by
    simp only [Pattern.Same,Select.filter_lt a₁ b₁]
  refine compress_first h keep ky ?_ small_pick ?_
    (List.mem_filter.mpr ⟨mx,kx⟩) (by rwa [post]) p q
  · exact ⟨i,List.mem_filter.mpr ⟨m,ki⟩,
      ⟨j,List.mem_filter.mpr ⟨mj,kj⟩,fun e => hi ((same i j ki kj).mp e)⟩,
      l,List.mem_filter.mpr ⟨ml,kl⟩,o,List.mem_filter.mpr ⟨mo,ko⟩,
      (same i l ki kl).mpr u,(same i o ki ko).mpr v,fun e => n ((same l o kl ko).mp e)⟩
  · have sub : (y::a).filter keep ⊆ names := fun _ m => of_decide_eq_true (List.mem_filter.mp m).2
    exact List.Nodup.length_le_of_subset (h.nodup.filter keep) sub

end Qwe.Rauzy.Plain
