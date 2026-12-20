import Qwe.Interleave
import Qwe.LiftGap

/-! A lifted gap contributes one more label than hidden variables.
Reversing it reverses the interleaved list and complements the sign of
every hidden occurrence. -/
namespace Qwe.Rauzy.Parity

def block (M : Nat) (l : Tag) (c : Contents) :=
  (M + l c.first) :: weave M l c.hidden

theorem block_rev {l : Tag} (M : Nat) (stable : Stable l) (c : Contents) :
    block M l c.rev = (block M l c).reverse := by
  obtain ⟨g,r⟩ := c
  induction r generalizing g with
  | nil => simp [block,Contents.rev,Contents.invert,weave,stable g]
  | cons x r ih =>
    have tail := ih x.gap
    simp only [block,Contents.rev,Contents.invert,weave_append,
      List.reverse_cons] at tail ⊢
    rw [←List.cons_append,tail]
    simp [weave,stable g]

theorem signs_rev (c : Contents) :
    signs c.rev.hidden + signs c.hidden = c.hidden.length := by
  obtain ⟨g,r⟩ := c
  induction r generalizing g with
  | nil => rfl
  | cons x r ih =>
    have tail := ih x.gap
    simp only [signs,Contents.rev,Contents.invert,List.countP_append] at tail ⊢
    cases eq : x.sign <;> simp [eq] <;> omega

theorem block_len (M : Nat) (l : Tag) (c : Contents) :
    (block M l c).length = 2*c.hidden.length+1 := by
  have len (u : Row) : (weave M l u).length = 2*u.length := by
    induction u with
    | nil => rfl
    | cons x u ih =>
      change (x.name :: (M + l x.gap) :: weave M l u).length = _
      simp only [List.length_cons,ih]
      omega
  rw [block,List.length_cons,len]

end Qwe.Rauzy.Parity
