import Qwe.BitRead

/-!
# Verifier on bit-list data

Each recursive clause inspects a bounded number of constructors and
performs a constant number of pointer/stack operations in addition to
the calls it charges. Natural numbers stand for unary lists. References
to unchanged identifiers, lists and tails are shared. The second
component is a cost annotation, erased when executing the decision
procedure. There are no unit-cost comparisons of unbounded integers.
-/
namespace Qwe.Bit

/-- Simultaneous descent of the two unary lists. -/
def cmp : Nat → Nat → Ordering × Nat
  | 0,0 => (.eq,1)
  | 0,_+1 => (.lt,1)
  | _+1,0 => (.gt,1)
  | i+1,j+1 =>
    let r := cmp i j
    (r.1, r.2+1)

theorem cmp_spec (i j : Nat) :
    ((cmp i j).1 = .eq ↔ i = j) ∧ ((cmp i j).1 = .lt ↔ i < j) ∧
    (cmp i j).2 ≤ i+1 := by
  induction i generalizing j with
  | zero => cases j <;> simp [cmp]
  | succ i ih =>
    cases j with
    | zero => simp [cmp]
    | succ j =>
      have s := ih j
      simp only [cmp,Nat.succ.injEq,Nat.succ_lt_succ_iff]
      exact ⟨s.1,s.2.1,Nat.succ_le_succ s.2.2⟩

def eqSym : Sym → Sym → Bool × Nat
  | .var i,.var j | .con i,.con j =>
    let p := cmp i j
    (decide (p.1 = .eq),p.2+1)
  | _,_ => (false,1)

theorem eqSym_spec (a b : Sym) :
    ((eqSym a b).1 = true ↔ a = b) ∧ (eqSym a b).2 ≤ ident a+2 := by
  cases a <;> cases b <;> simp [eqSym,ident,(cmp_spec _ _).1]
  all_goals exact (cmp_spec _ _).2.2

/-- Each visit increments a unary counter by at most one. -/
def count (i : Nat) : Word → Nat × Nat
  | [] => (0,1)
  | a::w =>
    let r := count i w
    let s := eqSym (.var i) a
    (if s.1 then r.1+1 else r.1, r.2+s.2+1)

theorem count_spec (i : Nat) (w : Word) :
    (count i w).1 = occ i w ∧ (count i w).2 ≤ w.length*(i+3)+1 := by
  induction w with
  | nil => simp [count,occ]
  | cons a w ih =>
    have s := eqSym_spec (.var i) a
    simp only [ident] at s
    simp only [count,occ,List.length_cons,Nat.succ_mul,ih.1,s.1]
    constructor
    · by_cases e : a = .var i <;> simp [e,Ne.symm,Nat.add_comm]
    · omega

/-- Constants must belong to the input alphabet. Only the first
three successors of the result of a count are inspected. -/
def validOne (k : Nat) (w : Word) : Sym → Bool × Nat
  | .con c =>
    let r := cmp c k
    (decide (r.1 = .lt),r.2+1)
  | .var i =>
    let r := count i w
    (decide (r.1 ≤ 2), r.2+1)

def allTests (k : Nat) (w : Word) : Word → Bool × Nat
  | [] => (true,1)
  | a::xs =>
    let r := validOne k w a
    let tail := allTests k w xs
    (r.1 && tail.1,r.2 + tail.2 + 1)

theorem allTests_iff (k : Nat) (w xs : Word) :
    (allTests k w xs).1 = true ↔ ∀ a ∈ xs, (validOne k w a).1 = true := by
  induction xs <;> simp [allTests, *]

def ValidInput (k : Nat) (e : Eqn) :=
  2 ≤ k ∧ AlphabetOn (List.range k) e ∧ Quadratic e

def inspect (k : Nat) (e : Eqn) : Bool × Nat :=
  let w := e.1 ++ e.2
  let r := allTests k w w
  (decide (2 ≤ k) && r.1, e.1.length+1 + r.2+1)

private theorem missing {i : Nat} {w : Word} (h : Sym.var i ∉ w) : occ i w = 0 := by
  induction w with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.mem_cons,not_or] at h
    simp [occ,Ne.symm h.1,ih h.2]

theorem inspect_iff (k : Nat) (e : Eqn) :
    (inspect k e).1 = true ↔ ValidInput k e := by
  simp only [inspect,Bool.and_eq_true,decide_eq_true_eq,allTests_iff,ValidInput]
  constructor
  · rintro ⟨a,b⟩
    refine ⟨a,?_,?_⟩
    · intro c m
      exact List.mem_range.mpr ((cmp_spec c k).2.1.mp (of_decide_eq_true (b _ m)))
    · intro i
      rw [←occ_append]
      by_cases hit : Sym.var i ∈ e.1 ++ e.2
      · simpa [validOne,(count_spec _ _).1] using b _ hit
      · rw [missing hit]; decide
  · rintro ⟨a,b,q⟩
    refine ⟨a,?_⟩
    intro x m
    cases x with
    | con c => exact decide_eq_true ((cmp_spec _ _).2.1.mpr (List.mem_range.mp (b _ m)))
    | var i => simpa [validOne,(count_spec _ _).1] using q i

def inspectLimit (N : Nat) := N+1 + (N*((N+1)*(N+3)+3)+1)+1

theorem allTests_bound (k : Nat) (w xs : Word) (N : Nat) (len : w.length ≤ N)
    (width : ∀ x ∈ xs, ident x ≤ N) :
    (allTests k w xs).2 ≤ xs.length*((N+1)*(N+3)+3)+1 := by
  induction xs with
  | nil => simp [allTests]
  | cons x xs ih =>
    specialize ih (fun x m => width _ (List.mem_cons_of_mem _ m))
    have le := width _ List.mem_cons_self
    have bound : (validOne k w x).2 ≤ (N+1)*(N+3)+2 := by
      cases x with
      | con c =>
        have h := (cmp_spec c k).2.2
        simp only [validOne,ident,Nat.succ_mul] at le ⊢
        omega
      | var i =>
        have h := (count_spec i w).2
        simp only [validOne,ident] at le ⊢
        have : w.length * (i+3) ≤ (N+1)*(N+3) := Nat.mul_le_mul (Nat.le_trans len (Nat.le_succ N)) (Nat.add_le_add_right le 3)
        omega
    simp only [allTests,List.length_cons,Nat.succ_mul]
    rw [Nat.succ_mul] at ih bound
    omega

theorem inspect_bound (k : Nat) (e : Eqn) (N : Nat) (len : size e ≤ N) (width : Width N e) :
    (inspect k e).2 ≤ inspectLimit N := by
  have l : (e.1 ++ e.2).length ≤ N := by simpa [size] using len
  have t := allTests_bound k _ _ N l width
  have mul := Nat.mul_le_mul_right ((N+1)*(N+3)+3) l
  unfold size at len
  simp only [inspect,inspectLimit]
  omega

end Qwe.Bit
