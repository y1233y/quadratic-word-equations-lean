import Qwe.Parity

/-! Inversions under a common expansion into odd blocks. The parity
change from a block interchange is the product of the two lengths.
Reversing an odd block of length 2k+1 contributes k modulo two. -/
namespace Qwe.Rauzy.Parity

private def cross : List Nat → List Nat → Nat
  | [],_ => 0
  | x :: a,u => cross a u + u.countP (fun y => decide (y < x))

private theorem inv_cat (a u : List Nat) :
    inv (a ++ u) = inv a + inv u + cross a u := by
  induction a with
  | nil => simp [cross,inv]
  | cons x a ih =>
    rw [List.cons_append,inv,List.countP_append,ih,inv,cross]
    omega

private theorem same_cross {a b u v : List Nat} (p : a.Perm b) (q : u.Perm v) :
    cross a u = cross b v := by
  have left : cross a u = cross b u := by
    induction p with
    | nil => rfl
    | cons x p ih => rw [cross,cross,ih]
    | swap x y l => simp only [cross]; omega
    | trans _ _ ih jh => exact ih.trans jh
  rw [left]
  clear p left
  induction b with
  | nil => rfl
  | cons x b ih => rw [cross,cross,ih,q.countP_eq]

theorem inv_append_congr {a b u v : List Nat} (p : a.Perm b) (q : u.Perm v) :
    (inv (a ++ u) + inv (b ++ v)) % 2 = (inv a + inv b + inv u + inv v) % 2 := by
  rw [inv_cat,inv_cat,same_cross p q]
  omega

private theorem exchange_blocks {a u : List Nat} (nd : (a ++ u).Nodup) :
    (inv (a ++ u) + a.length * u.length) % 2 = inv (u ++ a) % 2 := by
  induction a with
  | nil => simp
  | cons x a ih =>
    obtain ⟨fresh,tail⟩ := List.nodup_cons.mp nd
    have step := ih tail
    have shift := move_head x u a (fun m => fresh (List.mem_append_right _ m))
    have same := (List.perm_append_comm (l₁ := a) (l₂ := u)).countP_eq
      (fun y => decide (y < x))
    rw [List.cons_append,inv,same,List.length_cons,Nat.succ_mul]
    rw [inv] at shift
    omega

theorem odd_blocks {l r : List Nat} (p : l.Perm r) (nd : l.Nodup)
    (f : Nat → List Nat) (odd : ∀ i ∈ l, (f i).length % 2 = 1)
    (dist : (l.flatMap f).Nodup) :
    (inv (l.flatMap f) + inv (r.flatMap f)) % 2 = (inv l + inv r) % 2 := by
  induction p with
  | nil => rfl
  | @cons x a b p ih =>
    have tail := ih (List.nodup_cons.mp nd).2
      (fun i m => odd i (List.mem_cons_of_mem _ m)) (List.nodup_append.mp dist).2.1
    rw [List.flatMap_cons,List.flatMap_cons,inv_append_congr .rfl (p.flatMap_right f),
      inv,inv,p.countP_eq]
    omega
  | swap x y t =>
    have ne : y ≠ x := fun e => (List.nodup_cons.mp nd).1 (List.mem_cons.mpr (.inl e))
    have old := move_head y [x] t (by simp [ne])
    simp only [List.singleton_append,List.length_cons,List.length_nil] at old
    have prod : ((f y).length * (f x).length) % 2 = 1 := by
      rw [Nat.mul_mod,odd y (by simp),odd x (by simp)]
    simp only [List.flatMap_cons,←List.append_assoc] at dist ⊢
    have shift := exchange_blocks (List.nodup_append.mp dist).1
    rw [inv_append_congr List.perm_append_comm .rfl]
    omega
  | trans p _ ih jh =>
    have a := ih nd odd dist
    have b := jh (p.nodup nd) (fun i hi => odd i (p.mem_iff.mpr hi))
      ((p.flatMap_right f).nodup dist)
    omega

private theorem reverse_step {x : Nat} {a : List Nat} (nd : (x::a).Nodup) :
    (inv (x::a) + inv (x::a).reverse) % 2 =
      (inv a + inv a.reverse + a.length) % 2 := by
  have free := (List.nodup_cons.mp nd).1
  have shift := move_head x a.reverse [] (by simpa using free)
  simp only [List.append_nil,List.length_reverse] at shift
  have keep := inv_append_congr (List.Perm.refl [x]) (List.reverse_perm a).symm
  simp only [List.singleton_append] at keep
  rw [List.reverse_cons]
  omega

theorem odd_reverse {a : List Nat} (nd : a.Nodup) (k : Nat) (len : a.length = 2*k+1) :
    (inv a + k) % 2 = inv a.reverse % 2 := by
  induction k generalizing a with
  | zero =>
    obtain ⟨x,rfl⟩ := List.length_eq_one_iff.mp len
    simp
  | succ k ih =>
    match a with
    | [] | [_] => simp at len
    | x::y::p =>
      have first := reverse_step nd
      have tail := (List.nodup_cons.mp nd).2
      have second := reverse_step tail
      simp only [List.length_cons] at len first
      have rest := ih (List.nodup_cons.mp tail).2 (by omega)
      omega

end Qwe.Rauzy.Parity
