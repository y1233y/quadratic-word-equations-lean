import Qwe.AssemblyClaims
import Qwe.ActiveDefs

/-! The record of R losers, §11. A negative win flips exactly one
name. Any recorded variable stays positive until it becomes a head. -/
namespace Qwe.Negative
variable {s t : State} {a : Event} {x : Nat}

theorem Move.untouched (m : Move s a t) (ne : x ≠ a.loser) :
    negative t x = negative s x := by
  cases m with
  | top h _ | bottom h _ =>
    cases h <;> simp [event] at ne <;> simp [negative,ne]

theorem Move.turns_positive (m : Move s a t) (r : a.isR = true) :
    negative t a.loser = false := by
  cases m with
  | top h _ | bottom h _ =>
    cases h with
    | @pos x y _ _ _ l b _ same => simp [Event.isR,event,same] at r
    | @neg x y _ _ _ l b _ diff =>
      have hit : (l y != b y) = true := (Bool.and_eq_true _ _ |>.mp r).2
      simp only [negative,event,↓reduceIte]
      cases el : l y <;> cases eb : b y <;> simp_all

theorem Move.change (m : Move s a t) (neg : negative s x = true)
    (pos : negative t x = false) : a.isR = true ∧ x = a.loser := by
  have same : x = a.loser := by
    by_cases h : x = a.loser
    · exact h
    rw [m.untouched h,neg] at pos
    contradiction
  subst x
  refine ⟨?_,rfl⟩
  cases m with
  | top h _ | bottom h _ =>
    cases h with
    | pos => exact False.elim (by simp [event,negative] at neg pos; contradiction)
    | @neg x y _ _ _ l b _ diff =>
      simp only [event,negative] at neg
      simp [Event.isR,event,diff,neg]
      all_goals exact Ne.symm (by simpa using neg)
end Qwe.Negative

namespace Qwe.Rauzy

def record (L : List Nat) (a : Act) :=
  if a.2.isR then a.2.loser :: L else L

def Away (s : State) (L : List Nat) := ∀ x ∈ L, ¬ Active s x
def AllPositive (s : State) (L : List Nat) := ∀ x ∈ L, Negative.negative (forget s) x = false

/-- Record an R loser only after the R move. Every state before the
last one has avoided the active set. -/
inductive History (P : State → Prop) : State → List Nat → Prop where
  | nil {s : State} : P s → History P s []
  | snoc {s t : State} {L : List Nat} {a : Act} :
      History P s L → Away s L → Move s a t → P t → History P t (record L a)

variable {P : State → Prop} {s t : State} {L : List Nat} {a : Act} {x : Nat}

theorem History.last (h : History P s L) : P s := by cases h <;> assumption

theorem record_old (h : x ∈ L) (a : Act) : x ∈ record L a := by
  unfold record
  split
  · exact List.mem_cons_of_mem _ h
  · exact h

theorem record_fresh (h : a.2.isR = true) : a.2.loser ∈ record L a := by
  simp [record,h]

def Encounter (P : State → Prop) : Prop :=
  ∃ s t L a x, History P s L ∧ Away s L ∧ AllPositive s L ∧
    Move s a t ∧ P t ∧ a.2.negWin = true ∧ x ∈ record L a ∧ Active t x

end Qwe.Rauzy
