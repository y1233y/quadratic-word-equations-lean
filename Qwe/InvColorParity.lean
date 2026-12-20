import Qwe.InversionDefs

/-! Elementary identities for finite sums of bits used in both the
coloring and principal submatrix arguments. -/
namespace Qwe.Chords

variable {α β : Type}

theorem xor_and (a b c : Bool) : ((a ^^ b) && c) = ((a && c) ^^ (b && c)) := by
  cases c <;> simp

theorem and_xor (a b c : Bool) : (a && (b ^^ c)) = ((a && b) ^^ (a && c)) := by
  cases a <;> simp

theorem parity_xor (l : List α) (f g : α → Bool) :
    parity l (fun i => f i ^^ g i) = (parity l f ^^ parity l g) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [parity,ih,parity,parity,Bool.xor_assoc,Bool.xor_left_comm (g a),Bool.xor_assoc]

theorem parity_and (l : List α) (f : α → Bool) (b : Bool) :
    parity l (fun i => f i && b) = (parity l f && b) := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [parity,ih,parity,xor_and]

theorem parity_congr {l : List α} {f g : α → Bool} (h : ∀ i ∈ l, f i = g i) :
    parity l f = parity l g := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [parity,parity,h a List.mem_cons_self,ih (fun i m => h i (List.mem_cons_of_mem _ m))]

theorem parity_perm {l k : List α} (p : l.Perm k) (f : α → Bool) : parity l f = parity k f := by
  induction p with
  | nil => rfl
  | cons a _ ih => rw [parity,parity,ih]
  | swap a b l => exact Bool.xor_left_comm _ _ _
  | trans _ _ ih jh => exact ih.trans jh

theorem parity_zero {l : List α} {f : α → Bool} (h : ∀ i ∈ l, f i = false) :
    parity l f = false := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [parity,h a List.mem_cons_self,ih (fun i m => h i (List.mem_cons_of_mem _ m))]
    rfl

theorem parity_single {l : List α} {f : α → Bool} {i : α} (nd : l.Nodup)
    (mem : i ∈ l) (off : ∀ j ∈ l, j ≠ i → f j = false) : parity l f = f i := by
  induction l with
  | nil => contradiction
  | cons a l ih =>
    obtain ⟨fresh,nd⟩ := List.nodup_cons.mp nd
    rw [parity]
    rcases List.mem_cons.mp mem with rfl | m
    · rw [parity_zero (l := l) (f := f) (fun j h =>
        off j (List.mem_cons_of_mem _ h) (fun e => fresh (e ▸ h)))]
      simp
    · rw [off a List.mem_cons_self (fun e => fresh (e.symm ▸ m)),
        ih nd m (fun j h => off j (List.mem_cons_of_mem _ h))]
      simp

theorem parity_swap (l : List α) (k : List β) (f : α → β → Bool) :
    parity l (fun i => parity k (f i)) = parity k (fun j => parity l (fun i => f i j)) := by
  induction l with
  | nil => exact (parity_zero (fun _ _ => rfl)).symm
  | cons a l ih => simp only [parity,parity_xor,ih]

theorem parity_append (l k : List α) (f : α → Bool) :
    parity (l ++ k) f = (parity l f ^^ parity k f) := by
  induction l with
  | nil => simp [parity]
  | cons a l ih => rw [List.cons_append,parity,ih,parity,Bool.xor_assoc]

end Qwe.Chords
