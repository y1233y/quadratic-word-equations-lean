import Qwe.InducedPair

/-! §12. Distances from the low side of the insertion. No bound
on the graph diameter is assumed. Vertices are the first positive
component and edges are inversions in the two rows. -/
namespace Qwe.Rauzy.Return.Induced

inductive Reach (t : State) (K : Nat → Prop) (r : Bool) (j : Nat) : Nat → Nat → Prop where
  | start {x} : K x → pos t r x < pos t r j → Reach t K r j 0 x
  | later {k x y} : Reach t K r j k x → K y → Cross t r x y → Reach t K r j (k+1) y

variable {s t : State} {K : Nat → Prop} {q : Nat} {e : Act} {d r : Bool} {j k x y u i : Nat}

theorem Reach.live (h : Reach t K r j k x) : K x := by cases h <;> assumption

/-- Start in L and follow an inversion path in the connected restriction
to K. The shortest such walk is selected below. -/
theorem accessible (o : Orders t K j) (start : ∃ i, K i ∧ pos t r i < pos t r j) (ay : K y) :
    ∃ k, Reach t K r j k y := by
  obtain ⟨x,ax,lt⟩ := start
  have path := o.core.connected o.valid r ax ay
  clear ay
  induction path with
  | start => exact ⟨_,.start ax lt⟩
  | step _ live edge ih =>
    obtain ⟨k,h⟩ := ih
    exact ⟨k+1,.later h live edge⟩

structure Shortest (t : State) (K : Nat → Prop) (r : Bool) (j k x : Nat) : Prop where
  path : Reach t K r j k x
  least : ∀ i, Reach t K r j i x → k ≤ i

theorem minimize (h : Reach t K r j k x) : ∃ i, Shortest t K r j i x := by
  induction k using Nat.strongRecOn with
  | ind k ih =>
    by_cases shorter : ∃ i, i < k ∧ Reach t K r j i x
    · obtain ⟨i,l,p⟩ := shorter
      exact ih i l p
    · exact ⟨k,h,fun i p => Nat.le_of_not_gt (fun lt => shorter ⟨i,lt,p⟩)⟩

structure Route (t : State) (K : Nat → Prop) (r : Bool) (j k : Nat) (p : Nat → Nat) : Prop where
  minimal : ∀ i, i ≤ k → Shortest t K r j i (p i)
  edge : ∀ i, i < k → Cross t r (p i) (p (i+1))

theorem sequence (h : Shortest t K r j k x) : ∃ p, Route t K r j k p ∧ p k = x := by
  induction k generalizing x with
  | zero =>
    exact ⟨fun _ => x, ⟨fun i l => by obtain rfl := Nat.eq_zero_of_le_zero l; exact h,
      fun _ l => False.elim (Nat.not_lt_zero _ l)⟩, rfl⟩
  | succ k ih =>
    cases h.path with
    | @later _ y _ z l c =>
      have b : Shortest t K r j k y := ⟨z,fun i p => Nat.le_of_succ_le_succ
        (h.least _ (.later p l c))⟩
      obtain ⟨p,q,rfl⟩ := ih b
      let f := fun i => if i ≤ k then p i else x
      have fe : f (k+1) = x := by simp [f]; omega
      have old (i) (u : i ≤ k) : f i = p i := by simp [f,u]
      refine ⟨f,⟨?_,?_⟩,fe⟩
      · intro i a
        by_cases z : i ≤ k
        · rw [old _ z]; exact q.minimal _ z
        obtain rfl : i = k+1 := by omega
        rw [fe]; exact h
      · intro i a
        rw [old i (by omega)]
        by_cases z : i < k
        · rw [old _ z]; exact q.edge i z
        obtain rfl : i = k := by omega
        rw [fe]; exact c

variable {p : Nat → Nat}

theorem Route.live (h : Route t K r j k p) {i} (l : i ≤ k) : K (p i) :=
  (h.minimal i l).path.live

theorem Route.initial (h : Route t K r j k p) : pos t r (p 0) < pos t r j := by
  cases (h.minimal 0 (Nat.zero_le _)).path with
  | start _ l => exact l

theorem Route.high (h : Route t K r j k p) (ok : Orders t K j)
    {i} (l : 0 < i) (b : i ≤ k) : pos t r j < pos t r (p i) := by
  have neq := ok.diff (h.live b) r
  have no : ¬pos t r (p i) < pos t r j := fun lt =>
    Nat.not_le_of_lt l ((h.minimal i b).least _ (.start (h.live b) lt))
  omega

theorem Route.distinct (h : Route t K r j k p) {i a} (l : i < a) (b : a ≤ k) : p i ≠ p a := by
  intro e
  have r := (h.minimal i (by omega)).path
  rw [e] at r
  exact Nat.not_le_of_lt l ((h.minimal a b).least _ r)

theorem Route.induced (h : Route t K r j k p) {i a} (l : i+1 < a) (b : a ≤ k) :
    ¬ Cross t r (p i) (p a) := by
  intro c
  exact Nat.not_le_of_lt l ((h.minimal a b).least _ (.later (h.minimal i (by omega)).path (h.live b) c))

theorem choose (l : Distant s t K r j q) :
    ∃ k p, 2 ≤ k ∧ Route t K r j k p ∧ p k = q := by
  obtain ⟨_,re⟩ := accessible l.orders l.early l.selected
  obtain ⟨k,sm⟩ := minimize re
  obtain ⟨p,h,endp⟩ := sequence sm
  refine ⟨k,p,?_,h,endp⟩
  have lt := h.initial
  have up := l.right
  have down := l.remote _ (h.live (Nat.zero_le _)) lt
  by_cases a : k = 1
  · subst k
    have c := h.edge 0 (by decide)
    change Cross t r (p 0) (p 1) at c
    rw [endp] at c
    unfold Cross at c
    omega
  by_cases b : k = 0
  · subst k; rw [endp] at lt; omega
  omega

end Qwe.Rauzy.Return.Induced
