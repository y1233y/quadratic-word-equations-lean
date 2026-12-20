import Qwe.PaperOrdered

/-! The total many-one map of Corollary 3, with bounds in the
bit-list model. The external lower bound is a premise about the
source language, separate from the checked inclusion. -/
namespace Qwe.Bit.Ordered
variable {N : Nat}

theorem scan_time {w v : Word} (len : w.length + v.length ≤ N)
    (xs : Word) (width : ∀ a ∈ xs, ident a ≤ N) :
    (scan w v xs).2 ≤ xs.length * (N*(N+3)+5) + 1 := by
  induction xs with
  | nil => simp [scan]
  | cons x xs ih =>
    specialize ih (fun a m => width a (List.mem_cons_of_mem _ m))
    have h := width _ List.mem_cons_self
    rw [List.length_cons,Nat.succ_mul]
    cases x with
    | con => simp only [scan]; omega
    | var i =>
      change i ≤ N at h
      have p := (count_spec i w).2
      have q := (count_spec i v).2
      have r := Nat.mul_le_mul len (Nat.add_le_add_right h 3)
      rw [Nat.add_mul] at r
      simp only [scan]
      omega

theorem compare_time (u v : Word) (width : ∀ a ∈ u, ident a ≤ N) :
    (compareWords u v).2 ≤ u.length*(N+3)+1 := by
  induction u generalizing v with
  | nil => cases v <;> simp [compareWords]
  | cons a u ih =>
    cases v with
    | nil => simp [compareWords]
    | cons b v =>
      specialize ih v (fun a m => width a (List.mem_cons_of_mem _ m))
      have p := width _ List.mem_cons_self
      have q := (eqSym_spec a b).2
      simp only [compareWords,List.length_cons,Nat.succ_mul]
      omega

theorem test_time (k : Nat) (e : Eqn) (len : size e ≤ N) (width : Width N e) :
    (inspectOrdered k e).2 ≤ 16*(N+8)^3 := by
  have ic := Nat.le_trans (inspect_bound k _ _ len width) (inspect_cubic (u := N+8) (by omega))
  change e.1.length + e.2.length ≤ N at len
  have l := scan_time len e.1 (fun a m => width _ (List.mem_append_left _ m))
  have r := scan_time (show e.2.length+e.1.length ≤ N by omega) e.2
    (fun a m => width _ (List.mem_append_right _ m))
  have c := compare_time (N := N) (scan e.1 e.2 e.1).1.2 (scan e.2 e.1 e.2).1.2 (by
    rw [(scan_spec ..).2]
    exact fun a m => width _ (List.mem_append_left _ (List.mem_filter.mp m).1))
  have s : (scan e.1 e.2 e.1).1.2.length ≤ N := by
    rw [(scan_spec ..).2]
    exact Nat.le_trans (List.length_filter_le ..) (by omega)
  have p := to_cube (u := N+8) (by omega)
  have q := square_mono (u := N+8) (a := N) (b := N+3) (by omega) (by omega)
  have z := square_mono (u := N+8) (a := (scan e.1 e.2 e.1).1.2.length) (b := N+3)
    (by omega) (by omega)
  have a : N*(N+3)+5 ≤ 2*(N+8)^2 := by omega
  have t := Nat.mul_le_mul (show e.1.length + e.2.length ≤ N+8 by omega) a
  rw [Nat.add_mul,Nat.mul_left_comm (N+8) 2,Nat.mul_comm (N+8) ((N+8)^2),←Nat.pow_succ, show Nat.succ 2 = 3 from rfl] at t
  simp only [inspectOrdered]
  omega

theorem resources (s : Stream) :
    (transduce s).2 ≤ 24*(s.length + 8)^3 ∧
    (transduce s).1.length ≤ s.length+16 := by
  have p := Nat.le_trans (parseTime_le s) (parse_cubic (u := s.length+8) (by omega))
  have z := to_cube (u := s.length+8) (by omega)
  have small : no.length ≤ 16 := by decide
  unfold transduce
  cases h : parse s with
  | none => simp only; omega
  | some val =>
    obtain ⟨k,e⟩ := val
    have b := input_bound k e
    rw [←(parse_iff _ _ _).mp h] at b
    have c := test_time k e (by omega) b.2
    dsimp only
    split <;> omega

/-- Every reduction to regular-ordered satisfiability composes with
this map. The two inequalities account only for the new stage. -/
theorem transfer {A : Stream → Prop} (f : Stream → Stream)
    (cited : ∀ s, A s ↔ Source (f s)) :
    (∀ s, A s ↔ Language (transduce (f s)).1) ∧
    (∀ s, (transduce (f s)).2 ≤ 24*((f s).length+8)^3) ∧
    (∀ s, (transduce (f s)).1.length ≤ (f s).length + 16) :=
  ⟨fun s => (cited s).trans (correct _),fun _ => (resources _).1,fun _ => (resources _).2⟩

/-- On valid instances one can use the very same map f, without a scan. -/
theorem valid_transfer {A : Stream → Prop} (f : Stream → Nat × Eqn)
    (validOut : ∀ s, Instance (f s).1 (f s).2)
    (cited : ∀ s, A s ↔ SatOver (List.range (f s).1) (f s).2) :
    ∀ s, A s ↔ Language (input (f s).1 (f s).2) :=
  fun s => (cited s).trans (identity_on_instances (validOut s)).symm

end Qwe.Bit.Ordered

namespace Qwe.Bit.Ordered

/-- A source reduction takes at most P steps and writes at most P bits.
Composing it with the total map adds at most 24(P+8)^3 steps.
On valid instances even this extra stage can be omitted (valid_transfer).
No assumptions about the cost of computing the source reduction are
introduced by this lemma. -/
theorem compose {A : Stream → Prop} (f : Stream → Stream × Nat)
    (cited : ∀ s, A s ↔ Source (f s).1)
    {C k : Nat} (bound : ∀ s, (f s).1.length ≤ C*(s.length+8)^k ∧
      (f s).2 ≤ C*(s.length+8)^k) (s : Stream) :
    (A s ↔ Language (transduce (f s).1).1) ∧
      (transduce (f s).1).1.length ≤ (C+16)*(s.length+8)^k ∧
      (f s).2 + (transduce (f s).1).2 ≤
        (C + 24*(C+8)^3)*(s.length+8)^(k*3) := by
  obtain ⟨size,time⟩ := bound s
  obtain ⟨work,out⟩ := resources (f s).1
  have pos := Nat.pow_pos (n := k) (show 0 < s.length+8 by omega)
  refine ⟨(cited s).trans (correct _),by rw [Nat.add_mul]; omega,?_⟩
  have cap : (f s).1.length+8 ≤ (C+8)*(s.length+8)^k := by rw [Nat.add_mul]; omega
  have lift := Nat.mul_le_mul_left 24 (Nat.pow_le_pow_left cap 3)
  rw [Nat.mul_pow,←Nat.pow_mul,←Nat.mul_assoc] at lift
  rw [Nat.add_mul]
  exact Nat.add_le_add (Nat.le_trans time (Nat.mul_le_mul_left _
    (Nat.pow_le_pow_right (by omega) (by omega)))) (Nat.le_trans work lift)

end Qwe.Bit.Ordered
