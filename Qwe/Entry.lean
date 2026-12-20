import Qwe.EntrySmall
import Qwe.EntryPart0
import Qwe.EntryPart1
import Qwe.EntryPart2
import Qwe.EntryPart3

/-!
# Entry from negative heads (Finite check 29 and Appendix A.3)

The proof first verifies that the four batches cover exactly the
permutations of six names returned by 'orders'. It then proves the
stated upper bounds by legal directed paths. The checks do not claim
that any witness path is shortest.
-/
namespace Qwe.Entry

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem partitionSix : orders 6 = (part0 ++ part1) ++ (part2 ++ part3) := by
  decide +kernel

theorem checked6 : Covered (orders 6) 14 3848 := by
  rw [partitionSix]
  exact merge (merge checked0 checked1) (merge checked2 checked3)

theorem testCounts :
    (required 4).length = 12 ∧ (required 5).length = 212 ∧
    (required 6).length = 3848 := ⟨checked4.2, checked5.2, checked6.2⟩

/-- The cap gives 6, 10 and 14 moves on four, five and six names. -/
def cap (n : Nat) : Nat := 4 * n - 10

/-- Every eligible pair on 4–6 names has a path through irreducible
    states to a state projecting onto P, retaining both heads. -/
theorem finiteCheck29 {n : Nat} {p : Qwe.Local.Row}
    (lo : 4 ≤ n) (hi : n ≤ 6) (h : Eligible n p) : Goal p (cap n) := by
  have hp := included h
  have hn : n = 4 ∨ n = 5 ∨ n = 6 := by omega
  rcases hn with e | e | e
  · subst n
    exact checked4.1 p hp
  · subst n
    exact checked5.1 p hp
  · subst n
    exact checked6.1 p hp

theorem noSmallFailures {n : Nat} {p : Qwe.Local.Row}
    (lo : 2 ≤ n) (hi : n ≤ 3) (h : Eligible n p) : False := by
  have hp := included h
  have hn : n = 2 ∨ n = 3 := by omega
  rcases hn with e | e
  · rw [e, smallCases.1] at hp
    simp at hp
  · rw [e, smallCases.2] at hp
    simp at hp


open Qwe.Local

theorem indecomp_iff (p : Row) : indecomp (p.map Int.natAbs) = irreducible p := by
  simp [indecomp, irreducible, ← List.map_take, List.any_map, Function.comp_def]

theorem Through.forget {p q : Row} {d : Nat} (h : Through p d q) : Path p d q := by
  induction h with
  | stop => exact .stop _
  | step _ hs _ ih => exact .step hs ih

theorem Through.endIrreducible {p q : Row} {d : Nat} (h : Through p d q) :
    irreducible q = true := by
  induction h with
  | stop h => exact h
  | step _ _ _ ih => exact ih

theorem move_length {p q : Row} {b : Bool} (h : move p b = some q) :
    q.length = p.length := by
  unfold move at h
  split at h <;> try contradiction
  split at h <;> try contradiction
  split at h <;> try contradiction
  dsimp only at h
  split at h <;> try contradiction
  split at h <;> try contradiction
  split at h <;> try contradiction
  rename_i hdata
  simp only [Bool.and_eq_true, beq_iff_eq] at hdata
  cases h
  simpa [normalize] using hdata.1.2

theorem Through.sameSize {p q : Row} {d : Nat} (h : Through p d q) :
    q.length = p.length := by
  induction h with
  | stop => rfl
  | step _ hs _ ih => exact ih.trans (move_length hs)



/-- Evaluate values assigned to the unbarred variables on signed occurrences. -/
def evaluate (f : Nat → Int) (x : Int) := if x < 0 then -f x.natAbs else f x.natAbs

/-- The mathematical condition A of §6.4, for normalized nonempty rows.
    The values assigned on top must be nonincreasing, as must those
    obtained on the bottom after switching signs at barred occurrences. -/
def ConditionA (p : Row) : Prop :=
  ∃ f : Nat → Int, (∀ i, -1 ≤ f i ∧ f i ≤ 1) ∧ f 1 = 1 ∧ evaluate f (p.headD 0) = 1 ∧
    (∀ i j, 1 ≤ i → i ≤ j → j ≤ p.length → f i ≥ f j) ∧
    (p.map (evaluate f)).Pairwise (· ≥ ·)

private theorem decreasing_sound {l : List Int} (h : decreasing l = true) :
    l.Pairwise (· ≥ ·) := by
  induction l with
  | nil => exact .nil
  | cons x xs ih =>
    cases xs with
    | nil => simp
    | cons y ys =>
      simp only [decreasing, Bool.and_eq_true, decide_eq_true_eq] at h
      have htail := ih h.2
      apply List.pairwise_cons.mpr
      refine ⟨?_, htail⟩
      intro z hz
      rcases List.mem_cons.mp hz with e | hz
      · exact e.symm ▸ h.1
      · exact Int.le_trans ((List.pairwise_cons.mp htail).1 z hz) h.1

theorem cuts_witness {p : Row} (hh : p.headD 0 < 0) (h : hasA p = true) :
    ConditionA p := by
  obtain ⟨j,hj,h⟩ := List.any_eq_true.mp h
  obtain ⟨i,hi,h⟩ := List.any_eq_true.mp h
  obtain ⟨k,hk,e⟩ := List.mem_map.mp hj
  obtain ⟨l,hl,e'⟩ := List.mem_map.mp hi
  have hk' := List.mem_range.mp hk
  have hl' := List.mem_range.mp hl
  have hlow : 1 ≤ i := by omega
  have hcut : i ≤ j := by omega
  have hhi : j < (p.headD 0).natAbs := by unfold firstName at hk'; omega
  let f : Nat → Int := fun r => if r ≤ i then 1 else if r ≤ j then 0 else -1
  refine ⟨f, ?_, ?_, ?_, ?_, ?_⟩
  · intro r; unfold f; split <;> (try split) <;> omega
  · simp [f, hlow]
  · have hx : ¬(p.headD 0).natAbs ≤ i := by omega
    have hy : ¬(p.headD 0).natAbs ≤ j := by omega
    simp only [evaluate, f, hh, hx, hy, ↓reduceIte]
    rfl
  · intro x y _ hxy _
    unfold f
    split <;> split <;> (try split) <;> (try split) <;> omega
  · exact decreasing_sound h

theorem entryFromHypotheses {n : Nat} {p : Row}
    (lo : 4 ≤ n) (hi : n ≤ 6)
    (hp : (p.map Int.natAbs).Perm (indices n))
    (hb : p.headD 0 < 0)
    (ht : ∀ x ∈ p, x.natAbs = 1 → x < 0)
    (hirr : irreducible p = true)
    (h : ¬ConditionA p ∨ extraCases p = true) :
    Goal p (cap n) := by
  apply finiteCheck29 lo hi
  refine ⟨hp, hb, ht, (indecomp_iff p).trans hirr, ?_⟩
  rcases h with h | h
  · cases e : hasA p with
    | false => simp [qualifies, e]
    | true => exact False.elim (h (cuts_witness hb e))
  · simp [qualifies, h]


/-- The upper bound in §10 also guarantees an irreducible target of
    the same size and a valid path in the ordinary signed move graph. -/
theorem entryWitness {n : Nat} {p : Row}
    (lo : 4 ≤ n) (hi : n ≤ 6)
    (hp : (p.map Int.natAbs).Perm (indices n))
    (hb : p.headD 0 < 0)
    (ht : ∀ x ∈ p, x.natAbs = 1 → x < 0)
    (hirr : irreducible p = true)
    (h : ¬ConditionA p ∨ extraCases p = true) :
    ∃ q d k, d ≤ cap n ∧ Through p d q ∧ Path p d q ∧ q.length = n ∧
      irreducible q = true ∧ project q k = some pattern := by
  obtain ⟨q,d,k,hd,htg,hk⟩ := entryFromHypotheses lo hi hp hb ht hirr h
  have sz : p.length = n := by simpa [indices] using hp.length_eq
  exact ⟨q,d,k,hd,htg,htg.forget,htg.sameSize.trans sz,htg.endIrreducible,hk⟩

end Qwe.Entry
