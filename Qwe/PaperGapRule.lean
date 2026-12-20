import Qwe.InducedRun

/-! Equation (G) of §5.2, with arbitrary directed words in the gaps.
The list of losers is indexed in chronological order, so its final
position in the row is the reverse of the list computed here. -/
namespace Qwe.Rauzy.Return.Induced
open Signed

def lastGap : G → Row → G
  | h, [] => h
  | _, y::ys => lastGap (bar y.gap) ys

def shifted : G → Row → Row
  | _, [] => []
  | h, y::ys => reverseCell y h :: shifted (bar y.gap) ys

theorem shifted_length (h : G) (ys : Row) : (shifted h ys).length = ys.length := by
  induction ys generalizing h with
  | nil => rfl
  | cons y ys ih => simp [shifted,ih]

private theorem last_gap_eq (h : G) (ys : Row) (ne : ys ≠ []) :
    lastGap h ys = bar (ys.getLast ne).gap := by
  induction ys generalizing h with
  | nil => contradiction
  | cons y ys ih =>
    cases ys with
    | nil => rfl
    | cons z zs => exact ih (bar y.gap) (by simp)

private theorem shifted_at (h : G) (ys : Row) (i : Nat) (hi : i+1 < ys.length) :
    (shifted h ys)[i+1]'(by rwa [shifted_length]) =
      reverseCell ys[i+1] (bar ys[i].gap) := by
  induction i generalizing h ys with
  | zero =>
    cases ys with
    | nil => contradiction
    | cons y ys =>
      cases ys with
      | nil => contradiction
      | cons z zs => rfl
  | succ i ih =>
    cases ys with
    | nil => contradiction
    | cons y ys => exact ih _ _ (Nat.lt_of_succ_lt_succ hi)

/-- The three assignments of (G), including the case of one loser.
The other cells in the middle and suffix are unchanged. -/
theorem gap_rule (x : Cell) (xs m r : Row) (h : G) (ys : Row) (ne : ys ≠ []) :
    Burst (x::xs) (ys ++ m ++ reverseCell x h :: r)
      (m ++ reverseCell x (lastGap h ys) :: ((shifted h ys).reverse ++ r)) ys.length ∧
    lastGap h ys = bar (ys.getLast ne).gap ∧
    (shifted h ys).head? = some (reverseCell (ys.head ne) h) ∧
    ∀ i, ∀ hi : i+1 < ys.length, (shifted h ys)[i+1]'(by rwa [shifted_length]) =
      reverseCell ys[i+1] (bar ys[i].gap) := by
  refine ⟨?_,last_gap_eq h ys ne,?_,shifted_at h ys⟩
  · clear ne
    induction ys generalizing h r with
    | nil => exact .nil _
    | cons y ys ih =>
      have p := minus x y xs (ys ++ m) r h
      have q := ih (reverseCell y h :: r) (bar y.gap)
      simpa only [List.cons_append,List.append_assoc,shifted,lastGap,List.reverse_cons,
        List.nil_append,List.length_cons] using p.trans q
  · cases ys with
    | nil => contradiction
    | cons => rfl

end Qwe.Rauzy.Return.Induced
