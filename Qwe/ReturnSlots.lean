import Qwe.InducedFrame
import Qwe.InducedPair
import Qwe.InducedOrder

/-! Restore the row orders immediately before the R move. Replace q
by the opposite head in each order, and prepend the corresponding
negative head. This also works when the two rows are interchanged. -/
namespace Qwe.Rauzy.Return
open Select
variable {s t : State} {d b r : Bool} {e : Act} {i j z : Nat}

def Good (e : Act) (t : State) (i : Nat) := Mem t i ∧ i ≠ e.2.winner

namespace Insertion
variable (a : Insertion s e t d r j)
include a

theorem gx : head s d = e.2.winner := by
  obtain ⟨_,h⟩ := a.move.rows.first
  rw [head,h]
  rfl

theorem gy : head s (!d) = e.2.loser := by
  obtain ⟨_,_,h,_⟩ := a.move.rows.initial
  rw [head,h]
  rfl

theorem head_neg (b : Bool) : Neg s (head s b) := by
  obtain ⟨x,y⟩ := (Bool.and_eq_true _ _).mp a.move.lost
  rcases nondist d b with rfl|rfl
  · rw [a.gx]
    exact (flags a.move.step a.move.start.1).1.trans x
  · rw [a.gy]
    exact (flags a.move.step a.move.start.1).2.2.1.trans y

theorem j_ne : j ≠ e.2.loser := a.letter.ne a.move.finish a.move.active

theorem j_safe : Good e t j := by
  exact ⟨a.letter.mem,fun eq => a.out (eq.symm ▸ a.move.inside (!r))⟩

theorem safe (hi : Active t i) : Good e t i :=
  ⟨(hi.positive a.move.finish.1).1,(a.move.winner.ne a.move.finish hi).symm⟩

theorem mem (hi : Good e t i) : Mem s i := (mem_step a.move.step).mpr hi.1

theorem j_neg : Neg s j := by
  exact ((a.move.step.forget a.move.start.1).untouched a.j_ne).symm.trans a.letter.neg

theorem positive (hi : Active t i) (ne : i ≠ e.2.loser) : Positive s i :=
  ((a.move.step.forget a.move.start.1).untouched ne).symm.trans (hi.positive a.move.finish.1).2

theorem compare (gi : Good e t i) (gj : Good e t z)
    (lt : pos t b i < pos t b z) :
    pos s b (put s e.2.loser b i) < pos s b (put s e.2.loser b z) := by
  rcases nondist d b with rfl|rfl
  · simp [put,a.gy,a.move.rows.wins]; split <;> split <;> grind
  · simp only [put,Bool.not_not,a.gx]
    have near := a.move.near
    by_cases l : i = e.2.loser
    · subst i
      have nz : z ≠ e.2.loser := fun h => by rw [h] at lt; omega
      rw [ite_eq_left rfl,ite_eq_right nz]
      exact (a.move.rows.order _ a.move.rows.diff nz).mpr (by omega)
    rw [ite_eq_right l]
    by_cases n : z = e.2.loser
    · subst z
      rw [ite_eq_left rfl]
      have diff := different a.move.finish.1 (!d) gi.1 a.move.winner.mem gi.2
      exact (a.move.rows.order _ l a.move.rows.diff).mpr (by omega)
    rw [ite_eq_right n]
    exact (a.move.rows.order _ l n).mpr lt

theorem starts (b : Bool) (gi : Good e t i) (ne : i ≠ e.2.loser) :
    pos s b (head s b) < pos s b i := by
  have notHead : i ≠ head s b := by
    rcases nondist d b with rfl|rfl
    · rw [a.gx]; exact gi.2
    · rw [a.gy]; exact ne
  have diff := different a.move.start.1 b (a.mem gi) (head_mem a.move.start b) notHead
  have := head_zero s b
  omega

theorem after (hi : Active t i) : pos t (!r) i < pos t (!r) j := by
  have neq := a.letter.diff a.move.finish hi (!r)
  have no : ¬ pos t (!r) j < pos t (!r) i := fun h => a.out ⟨i,hi,h⟩
  omega

/-- Any insertion coming from the last R step gives the general data
of Lemma 34. The converse is not required. -/
theorem diagram : Induced.Diagram s t (Active t) r j e.2.loser := by
  have safe' (i : Nat) (h : Active t i ∨ i = j) : Good e t i := by
    rcases h with h|rfl
    · exact a.safe h
    · exact a.j_safe
  exact ⟨a.move.start.1,a.move.start.2.1,.inl a.move.start.2.2,
    ⟨a.move.finish.1,active_solid a.move.finish.1,a.letter.mem,
      fun hit => a.letter.ne a.move.finish hit rfl⟩,
    a.move.active,a.early,a.late,a.after,a.choice,
    fun {_} h _ => a.mem (safe' _ h),a.head_neg,a.j_neg,a.positive,
    fun b {_} h n => a.starts b (safe' _ h) n,
    fun {_ _ _} h k lt => a.compare (safe' _ h) (safe' _ k) lt⟩

end Insertion
end Qwe.Rauzy.Return
