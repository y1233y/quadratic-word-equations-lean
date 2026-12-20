import Std

/-!
# Subtraction and switches in Nielsen paths (§3.2)

A segment lists the side and the two symbols at every size-preserving move.
Its hypotheses concern adjacent heads and the individual weight updates.
The number of runs is computed from the sides, independently of the weights.

The segment bound is Lemma 9. The last results formalize the summation used
in Lemma 7. They do not assume that an arbitrary equation admits a solution.
The shortening of a run and the realization of a trace by equations are
separate combinatorial obligations.
-/

namespace Qwe.Runs

/-- Number of digits in base two, with zero assigned length zero. -/
def bits : Nat → Nat
  | 0 => 0
  | n + 1 => bits ((n + 1) / 2) + 1
termination_by x => x
decreasing_by omega

theorem bits_le_iff (x k : Nat) : bits x ≤ k ↔ x < 2 ^ k := by
  induction k generalizing x with
  | zero =>
    cases x <;> simp [bits]
  | succ k ih =>
    cases x with
    | zero =>
      rw [bits]
      have h : 0 < 2 ^ k := (ih 0).mp (by rw [bits]; omega)
      rw [Nat.pow_succ]
      omega
    | succ n =>
      rw [bits, Nat.succ_le_succ_iff, ih, Nat.pow_succ]
      omega

theorem bits_mono {x y : Nat} (h : x ≤ y) : bits x ≤ bits y :=
  (bits_le_iff _ _).mpr (Nat.lt_of_le_of_lt h ((bits_le_iff _ _).mp (Nat.le_refl _)))

/-- The first subtraction at a switch of equal bit lengths loses a bit. -/
theorem bits_sub_lt {x y : Nat} (hy : 0 < y) (heq : bits x = bits y) :
    bits (x - y) < bits x := by
  have hn : ¬ bits y ≤ 0 := by
    rw [bits_le_iff, Nat.pow_zero]
    omega
  let k := bits x - 1
  have hk : bits x = k + 1 := by dsimp [k]; omega
  have hx : x < 2 ^ (k + 1) := (bits_le_iff x _).mp (by omega)
  have hl : ¬ y < 2 ^ k := fun h => by have := (bits_le_iff y k).mpr h; omega
  rw [Nat.pow_succ] at hx
  have : bits (x - y) ≤ k := (bits_le_iff _ _).mpr (by omega)
  omega

variable {α : Type}

abbrev Weights (α : Type) := α → Nat

/-- The list of symbols is fixed throughout, so a symbol can keep its
last weight after disappearing. A list without duplicates gives the
potential of the paper. Multiplicities are allowed for convenience. -/
def potential (labels : List α) (q : Weights α) : Nat :=
  (labels.map fun x => bits (q x)).sum

theorem potential_mono {q r : Weights α} (labels : List α) (h : ∀ x, r x ≤ q x) :
    potential labels r ≤ potential labels q := by
  induction labels with
  | nil => exact Nat.le_refl _
  | cons x xs ih =>
    change bits (r x) + potential xs r ≤ bits (q x) + potential xs q
    exact Nat.add_le_add (bits_mono (h x)) ih

theorem potential_le {labels : List α} {q : Weights α} {L : Nat}
    (h : ∀ x ∈ labels, bits (q x) ≤ L) :
    potential labels q ≤ labels.length * L := by
  induction labels with
  | nil => simp [potential]
  | cons x xs ih =>
    have hx := h x (List.mem_cons_self ..)
    have ht := ih (fun y hy => h y (List.mem_cons_of_mem x hy))
    rw [List.length_cons, Nat.succ_mul]
    change bits (q x) + potential xs q ≤ _
    omega

private theorem potential_drop {labels : List α} {q r : Weights α} {x : α}
    (hx : x ∈ labels) (h : ∀ a, r a ≤ q a) :
    bits (q x) + potential labels r ≤ bits (r x) + potential labels q := by
  induction labels with
  | nil => cases hx
  | cons y ys ih =>
    change bits (q x) + (bits (r y) + potential ys r) ≤
           bits (r x) + (bits (q y) + potential ys q)
    rcases List.mem_cons.mp hx with hxy | hmem
    · subst y
      have := potential_mono ys h
      omega
    · have := bits_mono (h y)
      have := ih hmem
      omega

structure Move (α : Type) where
  side : Bool
  winner : α
  loser : α

/-- Weight update at one extension, including the positivity condition. -/
structure Subtract (labels : List α) (q : Weights α) (m : Move α)
    (r : Weights α) : Prop where
  active : m.winner ∈ labels
  pos : 0 < q m.loser
  legal : q m.loser ≤ q m.winner
  update : r m.winner = q m.winner - q m.loser
  keep : ∀ x, x ≠ m.winner → r x = q x

/-- In a run the winner stays in front. At a switch the previous
winner is the new loser. -/
def Follows (prev : Option (Move α)) (m : Move α) : Prop :=
  match prev with
  | none => True
  | some p => if p.side = m.side then m.winner = p.winner else m.loser = p.winner

/-- The inductive relation keeps the initial and final weight functions. -/
inductive Segment (labels : List α) :
    Option (Move α) → Weights α → List (Move α) → Weights α → Prop where
  | nil {p q} : Segment labels p q [] q
  | cons {p q m r ms z} (head : Follows p m) (sub : Subtract labels q m r)
      (tail : Segment labels (some m) r ms z) : Segment labels p q (m :: ms) z

def newRun (prev : Option (Move α)) (m : Move α) : Nat :=
  match prev with
  | none => 1
  | some p => if p.side = m.side then 0 else 1

/-- Count maximal nonempty blocks with constant winning side. -/
def countFrom (prev : Option (Move α)) : List (Move α) → Nat
  | [] => 0
  | m :: ms => newRun prev m + countFrom (some m) ms

def runs (ms : List (Move α)) : Nat := countFrom none ms

variable {labels : List α} {p : Option (Move α)} {q r z : Weights α}
    {m : Move α} {ms : List (Move α)} {L N : Nat}

theorem Subtract.mono (s : Subtract labels q m r) (x : α) : r x ≤ q x := by
  by_cases hx : x = m.winner
  · rw [hx, s.update]
    exact Nat.sub_le ..
  · exact Nat.le_of_eq (s.keep x hx)

/-- The potential term for the previous winner makes the local inequality
telescope. The extra unit is needed just once, for the very first move. -/
def lastBits (prev : Option (Move α)) (u : Weights α) : Nat :=
  match prev with
  | none => 0
  | some v => bits (u v.winner)

def first (prev : Option (Move α)) : Nat :=
  match prev with
  | none => 1
  | some _ => 0

theorem charge (h : Follows p m) (s : Subtract labels q m r) :
    newRun p m + lastBits p q + 2 * potential labels r ≤
      first p + bits (r m.winner) + 2 * potential labels q := by
  have hd := potential_drop s.active s.mono
  have hw := bits_mono (s.mono m.winner)
  cases p with
  | none =>
    simp only [newRun, lastBits, first]
    omega
  | some v =>
    simp only [Follows] at h
    simp only [newRun, lastBits, first]
    by_cases hs : v.side = m.side
    · rw [ite_eq_left hs] at h ⊢
      rw [← h]
      omega
    · rw [ite_eq_right hs] at h ⊢
      rw [← h]
      have hle := bits_mono s.legal
      by_cases heq : bits (q m.winner) = bits (q m.loser)
      · have hdigit : bits (r m.winner) < bits (q m.winner) := by
          rw [s.update]
          exact bits_sub_lt s.pos heq
        omega
      · omega

theorem Segment.mono (h : Segment labels p q ms z) (x : α) : z x ≤ q x := by
  induction h with
  | nil => exact Nat.le_refl _
  | cons _ sub _ ih => exact Nat.le_trans ih (sub.mono x)

private theorem telescoping (h : Segment labels p q ms z)
    (bound : ∀ x ∈ labels, bits (q x) ≤ L) (prev : ∀ v, p = some v → v.winner ∈ labels) :
    countFrom p ms + lastBits p q + 2 * potential labels z ≤
      first p + L + 2 * potential labels q := by
  induction h with
  | @nil p q =>
    cases p with
    | none => simp [countFrom, lastBits, first]
    | some v =>
      have hv := bound v.winner (prev v rfl)
      simp only [countFrom, lastBits, first]
      omega
  | @cons p q m r ms z head sub tail ih =>
    have step := charge head sub
    have next := ih (fun x hx => Nat.le_trans (bits_mono (sub.mono x)) (bound x hx))
      (by intro v hv; cases hv; exact sub.active)
    simp only [first, lastBits] at next
    rw [countFrom]
    omega

/-- Lemma 9. A segment with initial bit lengths bounded by L and a
decrease D of the total bit length has at most 1 + L + 2D runs. -/
theorem segment_bound (h : Segment labels none q ms z)
    (init : ∀ x ∈ labels, q x < 2 ^ L) :
    runs ms ≤ 1 + L + 2 * (potential labels q - potential labels z) := by
  have ht := telescoping h (fun x hx => (bits_le_iff _ _).mpr (init x hx))
    (by intro v hv; cases hv)
  simp only [first, lastBits] at ht
  unfold runs
  omega

/-- A list of size-preserving segments. At a segment boundary a
size-decreasing operation may drop weights, but may not increase them. -/
inductive Trace (labels : List α) :
    Weights α → List (List (Move α)) → Weights α → Prop where
  | nil {q : Weights α} : Trace labels q [] q
  | cons {q : Weights α} {s : List (Move α)} {r t : Weights α} {ss : List (List (Move α))} {z : Weights α} (seg : Segment labels none q s r)
      (le : ∀ x, t x ≤ r x) (tail : Trace labels t ss z) :
      Trace labels q (s :: ss) z

def totalRuns (ss : List (List (Move α))) : Nat := (ss.map runs).sum

variable {ss : List (List (Move α))}

private theorem trace_charge (h : Trace labels q ss z)
    (init : ∀ x ∈ labels, q x < 2 ^ L) :
    totalRuns ss + 2 * potential labels z ≤ ss.length * (1 + L) + 2 * potential labels q := by
  induction h with
  | nil => simp [totalRuns]
  | @cons q s r t ss z seg le _ ih =>
    have one := telescoping seg (fun x hx => (bits_le_iff _ _).mpr (init x hx))
      (by intro v hv; cases hv)
    simp only [first, lastBits] at one
    have lower := potential_mono labels le
    have rest := ih (fun x hx => Nat.lt_of_le_of_lt (Nat.le_trans (le x) (seg.mono x)) (init x hx))
    rw [List.length_cons, Nat.succ_mul ss.length (1 + L)]
    change runs s + totalRuns ss + 2 * potential labels z ≤ _
    unfold runs
    omega

/-- The global count for the accepting path in Lemma 7. -/
theorem total_runs_bound (h : Trace labels q ss z) (init : ∀ x ∈ labels, q x < 2 ^ L)
    (alphabet : labels.length ≤ N) (segments : ss.length ≤ N + 1) :
    totalRuns ss ≤ (N + 1) * (1 + L) + 2 * (N * L) := by
  have charge_all := trace_charge h init
  have p := potential_le (fun x hx => (bits_le_iff _ _).mpr (init x hx))
  have hs := Nat.mul_le_mul_right (1 + L) segments
  have hl := Nat.mul_le_mul_right L alphabet
  omega

/-- If each run is replaced by at most N steps and there are at most
N further steps, the cost is bounded by the explicit polynomial 7N²L. -/
theorem cost_bound (h : Trace labels q ss z) (init : ∀ x ∈ labels, q x < 2 ^ L)
    (alphabet : labels.length ≤ N) (segments : ss.length ≤ N + 1)
    (hN : 1 ≤ N) (hL : 1 ≤ L) {cost : Nat} (short : cost ≤ N * totalRuns ss + N) :
    cost ≤ 7 * N ^ 2 * L := by
  have r := total_runs_bound h init alphabet segments
  have p := Nat.mul_le_mul (show N + 1 ≤ N + N by omega) (show 1 + L ≤ L + L by omega)
  rw [Nat.add_mul N N (L + L), Nat.mul_add N L L] at p
  have six : totalRuns ss ≤ 6 * (N * L) := by omega
  have many := Nat.mul_le_mul_left N six
  rw [← Nat.mul_assoc N 6, Nat.mul_comm N 6, Nat.mul_assoc] at many
  have hpos : 1 ≤ N * L := Nat.mul_le_mul hN hL
  have hlin := Nat.mul_le_mul_left N hpos
  rw [Nat.mul_one] at hlin
  have : cost ≤ 7 * (N * (N * L)) := by omega
  simpa only [Nat.pow_two, Nat.mul_assoc] using this

end Qwe.Runs
