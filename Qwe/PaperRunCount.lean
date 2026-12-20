import Qwe.Runs

/-! §3.1, Lemma 9. Record the initial and final bit lengths of
each maximal run. Count the two types of switches separately. -/
namespace Qwe.Paper.RunCount
open Runs

/-- The first run has lengths b,c. The indices record the number of
changes, total drop, total upward jump, equal changes and final length.
Each constructor accounts for one whole run. -/
inductive Book (L : Nat) : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Prop where
  | last {b c} : c ≤ b → b ≤ L → Book L b c 0 (b-c) 0 0 c
  | more {b c x y n d u e z} : c ≤ b → b ≤ L → c ≤ x → (c = x → y < x) →
      Book L x y n d u e z →
      Book L b c (n+1) (b-c+d) (x-c+u) ((if c = x then 1 else 0)+e) z

variable {L b c n d u e z : Nat}

/-- The identity U + b₁ = cᵣ + D and the two switch bounds.
Reserve the first drop for a possible preceding equal switch. -/
theorem totals (h : Book L b c n d u e z) :
    u + b = z + d ∧ z ≤ L ∧ n ≤ u + e ∧ e + (b-c) ≤ d := by
  induction h with
  | last => omega
  | more a h gap fall _ ih => split <;> omega

theorem extend (h : Book L b c n d u e z) {a : Nat} (lo : b ≤ a) (hi : a ≤ L) :
    Book L a c n (a-b+d) u e z := by
  cases h with
  | last x y =>
    rw [show a-b+(b-c) = a-c by omega]
    exact .last (by omega) hi
  | @more _ _ x y n d u e z k _ g f rest =>
    rw [show a-b+(b-c+d) = a-c+d by omega]
    exact .more (by omega) hi g f rest

variable {α : Type} {xs : List α} {q r w : Weights α} {m : Move α} {ms : List (Move α)}

private theorem drop_eq (s : Subtract xs q m r) (nd : xs.Nodup) :
    potential xs q = bits (q m.winner) - bits (r m.winner) + potential xs r := by
  have pos := bits_mono (s.mono m.winner)
  have aux (l : List α) (ok : l.Nodup) (mem : m.winner ∈ l) :
      potential l q = bits (q m.winner) - bits (r m.winner) + potential l r := by
    induction l with
    | nil => cases mem
    | cons x l ih =>
      obtain ⟨away,tail⟩ := List.nodup_cons.mp ok
      change bits (q x) + potential l q = _ + (bits (r x) + potential l r)
      by_cases a : x = m.winner
      · subst x
        have eq : potential l q = potential l r := by
          unfold potential
          rw [List.map_congr_left (g := fun t => bits (r t))
            (fun t h => congrArg bits (s.keep t (by rintro rfl; contradiction)).symm)]
        omega
      rw [s.keep x a,ih tail ((List.mem_cons.mp mem).resolve_left (Ne.symm a))]
      omega
  exact aux xs nd s.active

/-- Construct the records from right to left. At a change, the first
subtraction of the next run has already been performed. -/
private theorem record (seg : Segment xs (some m) q ms w) (nd : xs.Nodup)
    (cap : ∀ a ∈ xs, bits (q a) ≤ L) (mem : m.winner ∈ xs) :
    ∃ c d u e z, Book L (bits (q m.winner)) c (countFrom (some m) ms) d u e z ∧
      potential xs q = d + potential xs w ∧ c ≤ bits (q m.winner) := by
  induction ms generalizing q m with
  | nil =>
    cases seg
    refine ⟨_,_,_,_,_,.last (Nat.le_refl _) (cap _ mem),by simp,Nat.le_refl _⟩
  | cons a ms ih =>
    cases seg with
    | @cons _ _ _ r _ _ head sub tail =>
      obtain ⟨y,d,u,e,z,book,bal,low⟩ := ih tail
        (fun x hx => Nat.le_trans (bits_mono (sub.mono x)) (cap x hx)) sub.active
      have one := extend book (bits_mono (sub.mono a.winner)) (cap _ sub.active)
      have shift := drop_eq sub nd
      simp only [Follows] at head
      rw [countFrom]
      by_cases stays : m.side = a.side
      · rw [ite_eq_left stays] at head
        simp only [newRun,stays,↓reduceIte,Nat.zero_add,←head]
        have le := bits_mono (sub.mono a.winner)
        exact ⟨_,_,_,_,_,one,by omega,by omega⟩
      rw [ite_eq_right stays] at head
      simp only [newRun,stays,↓reduceIte,Nat.add_comm 1]
      have jump : bits (q m.winner) ≤ bits (q a.winner) := head ▸ bits_mono sub.legal
      have equal (h : bits (q m.winner) = bits (q a.winner)) :
          y < bits (q a.winner) := by
        apply Nat.lt_of_le_of_lt low
        rw [sub.update]
        exact bits_sub_lt sub.pos (by rw [head,h])
      refine ⟨_,_,_,_,_,.more (Nat.le_refl _) (cap _ mem) jump equal one,?_,Nat.le_refl _⟩
      omega

theorem lemma9 (h : Segment xs none q ms w) (nd : xs.Nodup)
    (cap : ∀ a ∈ xs, bits (q a) ≤ L) :
    runs ms ≤ 1 + L + 2 * (potential xs q - potential xs w) := by
  cases h with
  | nil => simp [runs,countFrom]
  | @cons _ _ m r ms _ _ sub tail =>
    obtain ⟨c,d,u,e,z,book,bal,_⟩ := record tail nd
      (fun x hx => Nat.le_trans (bits_mono (sub.mono x)) (cap x hx)) sub.active
    have allRuns := extend book (bits_mono (sub.mono m.winner)) (cap _ sub.active)
    have sums := totals allRuns
    have shift := drop_eq sub nd
    simp only [runs,countFrom,newRun]
    omega

end Qwe.Paper.RunCount
