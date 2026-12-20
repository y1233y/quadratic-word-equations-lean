import Qwe.HardEmit
import Qwe.HardPartition
import Qwe.BitLimit

/-! # A bit-string reduction from exact cover by 3-sets

No hardness theorem is declared as an axiom. This file proves the actual
map, including its behavior on malformed strings, its equivalence, its
time bound in the bit-list model, and its output bound. As usual the
NP-hardness of X3C itself is an external starting point.
-/
namespace Qwe.Hard
open Bit

/-- On ill-formed input, the output [] is not a valid equation code. -/
def transduce (s : Stream) : Stream × Nat :=
  let p := decodeX s
  match p.1 with
  | none => ([],p.2+1)
  | some (n,ts) =>
    let q := buildTests n ts
    let bits := output (emit q.1)
    (bits, p.2+1+q.2+packTime q.1+bits.length)

def reduce (s : Stream) := (transduce s).1

theorem reduce_on {s : Stream} {n : Nat} {ts : List Triple}
    (h : (decodeX s).1 = some (n,ts)) :
    reduce s = input 2 (equation n ts) := by
  simp only [reduce,transduce,h,build_eq,emit_eq,output_eq,equation]

theorem correctness (s : Stream) : X3C s ↔ Language (reduce s) := by
  constructor
  · rintro ⟨n,ts,e,b,ok⟩
    rw [reduce_on ((decode_iff _ _ _).mpr ⟨e,b⟩)]
    exact (reduction_iff b).mp ok
  · cases h : (decodeX s).1 with
    | none =>
      have bad : reduce s = [] := by simp [reduce,transduce,h]
      rw [bad]
      rintro ⟨k,e,eq,_⟩
      have := (parse_iff _ _ _).mpr eq
      contradiction
    | some p =>
      obtain ⟨n,ts⟩ := p
      obtain ⟨e,b⟩ := (decode_iff _ _ _).mp h
      rw [reduce_on h]
      exact fun yes => ⟨n,ts,e,b,(reduction_iff b).mpr yes⟩

def outputLimit (N : Nat) := (35*N+11*N)*(5*N+4)+5

def totalLimit (N : Nat) :=
  decodeLimit N + 1 + testsLimit N + (35*N+11*N+2*(N+N)+2) + outputLimit N

theorem cost (s : Stream) :
    (reduce s).length ≤ outputLimit s.length ∧ (transduce s).2 ≤ totalLimit s.length := by
  have prep := decode_time s
  cases h : (decodeX s).1 with
  | none =>
    simp only [reduce,transduce,h,List.length_nil,totalLimit]
    omega
  | some p =>
    obtain ⟨n,ts⟩ := p
    obtain ⟨eq,ok⟩ := (decode_iff _ _ _).mp h
    have lower := source_lower n ts
    rw [←eq] at lower
    have a : n ≤ s.length := by omega
    have b : ts.length ≤ s.length := by omega
    have u := build_bound n s.length ts a b
    have enc : (input 2 (equation n ts)).length ≤ outputLimit s.length :=
      Nat.le_trans (bit_length ok)
        (Nat.add_le_add_right (Nat.mul_le_mul (by omega) (by omega)) 5)
    have packing := packTime_eq (tests n ts)
    rw [←equation,size_eq ok] at packing
    have num : (tests n ts).length = ts.length+n := by simp [tests]
    rw [num] at packing
    refine ⟨by rw [reduce_on h]; exact enc,?_⟩
    unfold equation at enc
    simp only [transduce,h,build_eq,output_eq,emit_eq,totalLimit]
    omega

/-- The first two bounds are respectively cubic and quadratic in the
source bit length. The target language checks that the alphabet is
non-unary and supplied as part of the input, and checks quadraticity. -/
theorem reduction :
    (∀ s, (transduce s).2 ≤ totalLimit s.length) ∧
    (∀ s, (reduce s).length ≤ outputLimit s.length) ∧
    (∀ s, X3C s ↔ Language (reduce s)) :=
  ⟨fun s => (cost s).2,fun s => (cost s).1,correctness⟩

theorem quadratic_length (N : Nat) : outputLimit N ≤ 230*(N+8)^2 := by
  let u := N+8
  have r := Nat.mul_le_mul (show 35*N+11*N ≤ 46*u by unfold u; omega)
    (show 5*N+4+1 ≤ 5*u by unfold u; omega)
  rw [Nat.mul_mul_mul_comm, ←Nat.pow_two] at r
  by_cases z : N = 0
  · subst N; decide
  rw [Nat.mul_succ] at r
  unfold outputLimit
  change _ ≤ 230*u^2
  omega

theorem cubic (N : Nat) : totalLimit N ≤ 320*(N+8)^3 := by
  let u := N+8
  have h : N+8 ≤ u := Nat.le_refl _
  have p := to_cube (u := u) (by omega)
  have d := parse_cubic (N := N) (u := u) (by omega)
  have e := quadratic_length N
  change outputLimit N ≤ 230*u^2 at e
  have a : N*(6*N+8) ≤ 6*u^2 := by
    have r := Nat.mul_le_mul (show N ≤ u by omega) (show 6*N+8 ≤ 6*u by omega)
    rw [Nat.mul_left_comm u 6,←Nat.pow_two] at r
    exact r
  have b := square_mono (u := u) (a := N) (b := N+2+1) (by omega) (by omega)
  have f : N*(3*N+4) ≤ 3*u^2 := by
    have r := Nat.mul_le_mul (show N ≤ u by omega) (show 3*N+4 ≤ 3*u by omega)
    rw [Nat.mul_left_comm u 3,←Nat.pow_two] at r
    exact r
  have g : N*((N*(3*N+4)+2)+1) ≤ 4*u^3 := by
    have r := Nat.mul_le_mul (show N ≤ u by omega) (show N*(3*N+4)+2+1 ≤ 4*u^2 by omega)
    rw [Nat.mul_left_comm u 4,Nat.mul_comm u (u^2),←Nat.pow_succ] at r
    exact r
  change _ ≤ 320*u^3
  unfold totalLimit decodeLimit testsLimit
  omega

/-- A many-one reduction with explicit bounds on every input bit string. -/
theorem bit_reduction :
    (∀ s, (transduce s).2 ≤ 320*(s.length+8)^3) ∧
    (∀ s, (reduce s).length ≤ 230*(s.length+8)^2) ∧
    (∀ s, X3C s ↔ Language (reduce s)) :=
  ⟨fun s => Nat.le_trans (cost s).2 (cubic _),
    fun s => Nat.le_trans (cost s).1 (quadratic_length _),correctness⟩

end Qwe.Hard
