import Qwe.Semantics
import Qwe.Quadratic
import Qwe.Runs

/-! Following a valuation. A solution yields a finite sequence of legal
transitions with suffix valuations. We derive the weight constraints. -/
namespace Qwe
open Runs

def Covers (labels : List Sym) (e : Eqn) : Prop :=
  ∀ i, 0 < occ i e.1 + occ i e.2 → Sym.var i ∈ labels

theorem initial_cover (e : Eqn) : Covers (e.1 ++ e.2) e := by
  have aux (i : Nat) (w : Word) : 0 < occ i w → Sym.var i ∈ w := by
    induction w with
    | nil => simp [occ]
    | cons a w ih =>
      by_cases eq : a = Sym.var i
      · subst a; simp
      · simp only [occ, ite_eq_right eq, Nat.zero_add]
        exact fun h => List.mem_cons_of_mem _ (ih h)
  intro i hi
  exact aux i _ (by rw [occ_append]; exact hi)

theorem Covers.step {labels : List Sym} {e f : Eqn} (cov : Covers labels e)
    (s : Step e f) (q : Quadratic e) : Covers labels f :=
  fun i h => Nat.lt_of_lt_of_le h ((s.control q).2 i) |> cov i

def wt (h : Val) (x : Sym) := (image h x).length

theorem subtraction {labels : List Sym} {h : Val} {x : Nat} {y : Sym} {z : List Nat}
    (side : Bool) (cover : Sym.var x ∈ labels)
    (hy : image h y ≠ []) (hx : h x = image h y ++ z) :
    Subtract labels (wt h) ⟨side, .var x, y⟩ (wt (put h x z)) := by
  refine ⟨cover, ?_, ?_, ?_, ?_⟩
  · change 0 < (image h y).length
    exact List.length_pos_iff.mpr hy
  · simp [wt, image, hx]
  · simp [wt, image, put, hx]
  · intro a ha
    cases a with
    | con => rfl
    | var i =>
      have ne : i ≠ x := by intro hi; subst i; exact ha rfl
      simp [wt, image, put, ne]

theorem Good.nonincreasing {h g : Val} {e f : Eqn} (s : Good h e g f) :
    ∀ a, wt g a ≤ wt h a := by
  cases s with
  | eraseL | eraseR | cancel => exact fun a => Nat.le_refl _
  | @extendL x y u v z hn hy hx =>
    exact (subtraction (labels := [.var x]) false (by simp) hy hx).mono
  | @extendR x y u v z hn hy hx =>
    exact (subtraction (labels := [.var x]) true (by simp) hy hx).mono

end Qwe
