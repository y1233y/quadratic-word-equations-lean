import Qwe.HardQuadratic
import Qwe.BitVerifier

/-! # The binary equation has 35m + 11n symbols
There are 32 symbols per choice test, 11 per vertex, plus three
incidences per triple. Variable identifiers have value less than 5m. -/
namespace Qwe.Hard

def total (f : α → Nat) : List α → Nat
  | [] => 0
  | x::xs => f x + total f xs

theorem total_add (xs : List α) (f g : α → Nat) :
    total (fun x => f x + g x) xs = total f xs + total g xs := by
  induction xs <;> simp [total, *] <;> omega

theorem total_const (c : Nat) (xs : List α) :
    total (fun _ => c) xs = xs.length * c := by
  induction xs <;> simp [total,Nat.succ_mul,Nat.add_comm, *]

theorem total_append (xs ys : List α) (f : α → Nat) :
    total f (xs ++ ys) = total f xs + total f ys := by
  induction xs <;> simp [total,Nat.add_assoc, *]

theorem total_map (xs : List α) (f : β → Nat) (g : α → β) :
    total f (xs.map g) = total (fun x => f (g x)) xs := by
  induction xs <;> simp [total, *]

private theorem delta (v n : Nat) :
    total (fun x => if x = v then 1 else 0) (List.range n) =
      if v < n then 1 else 0 := by
  induction n with
  | zero => simp [total]
  | succ n ih =>
    rw [List.range_succ,total_append,ih]
    simp only [total]
    split <;> split <;> split <;> omega

private theorem incident_size (n i : Nat) (t : Triple)
    (h : t.a < n ∧ t.b < n ∧ t.c < n) :
    total (fun x => (incident x i t).length) (List.range n) = 3 := by
  let d := fun v x : Nat => if x = v then 1 else 0
  have eq : (fun x => (incident x i t).length) = (fun x => d t.a x + d t.b x + d t.c x) := by
    funext x
    have ab := t.ab
    have bc := t.bc
    have ac := t.ac
    simp only [d,incident]
    grind
  rw [eq,total_add,total_add]
  simp [d,delta,h.1,h.2.1,h.2.2]

theorem column_size (n i : Nat) (ts : List Triple) (h : Bounded n ts) :
    total (fun x => (column x i ts).length) (List.range n) = 3*ts.length := by
  induction ts generalizing i with
  | nil => simp only [column,List.length_nil,total_const,Nat.mul_zero]
  | cons t ts ih =>
    have lim := incident_size n i t (h t List.mem_cons_self)
    have a := ih (i+1) (fun x m => h x (List.mem_cons_of_mem _ m))
    simp only [column,List.length_append,total_add,lim,a,List.length_cons,Nat.mul_succ]
    omega

theorem pack_size (ts : List Test) :
    size (pack ts) = total (fun t => t.pat.length + t.text.length + 10) ts := by
  simp only [size,pack,List.length_map,together]
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    simp only [List.map_cons,List.flatMap_cons,List.length_append,total]
    rw [left,List.length_append,List.length_map,show sep.length = 5 by decide]
    omega

theorem size_eq {ts : List Triple} {n : Nat} (h : Bounded n ts) :
    size (equation n ts) = 35*ts.length + 11*n := by
  rw [equation,pack_size,tests,total_append,total_map,total_map]
  change total (fun _ => 32) (List.range ts.length) +
    total (fun x => (column x 0 ts).length + 1 + 10) (List.range n) = _
  rw [total_const,total_add,total_add,column_size n _ _ h,total_const,total_const]
  simp only [List.length_range]
  omega

private theorem occ_mem {w : Word} {j : Nat} (h : Sym.var j ∈ w) : 0 < occ j w := by
  induction w with
  | nil => contradiction
  | cons c w ih =>
    rcases List.mem_cons.mp h with rfl|m
    · simp [occ]; omega
    · rw [occ]
      have := ih m
      omega

theorem width_eq (ts : List Triple) (n : Nat) :
    Bit.Width (5*ts.length+1) (equation n ts) := by
  intro x m
  cases x with
  | con c =>
    have a := alphabet n ts c m
    simp [Bit.ident] at *
    omega
  | var j =>
    have a := occ_mem m
    rw [occ_append,ground,Nat.add_zero] at a
    have b := names_bounded n ts j a
    simp only [Bit.ident]
    omega

theorem bit_length {ts : List Triple} {n : Nat} (h : Bounded n ts) :
    (Bit.input 2 (equation n ts)).length ≤ (35*ts.length + 11*n)*(5*ts.length+4)+5 := by
  have b := Bit.input_upper 2 (width_eq ts n)
  rw [size_eq h] at b
  exact b

theorem reduction_iff {ts : List Triple} {n : Nat} (h : Bounded n ts) :
    ExactCover n ts ↔ Bit.Language (Bit.input 2 (equation n ts)) := by
  rw [Bit.language_input, binary_iff h]
  change _ ↔ (2 ≤ 2 ∧ AlphabetOn [0,1] _ ∧ Quadratic _) ∧ SatOver [0,1] _
  simp [alphabet]

end Qwe.Hard
