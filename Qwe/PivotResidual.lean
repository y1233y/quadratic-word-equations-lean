import Qwe.PivotSolve
import Qwe.InvColorParity

/-! Symmetric elimination of a full principal submatrix. The residual
rows vanish on the eliminated columns. They have the same values as
the original rows once the eliminated equations have been solved. -/
namespace Qwe.Rauzy.Inversion
open Chords

variable {M C : Matrix} {l p q : List Nat} {i j : Nat}

theorem dot_symm (sym : Symm M l) (a : p ⊆ l) (b : q ⊆ l) (x y : Bits) :
    Chords.parity q (fun j => dot M p x j && y j) =
    Chords.parity p (fun i => dot M q y i && x i) := by
  unfold dot
  simp only [← parity_and]
  rw [parity_swap q p (fun j i => M j i && x i && y j)]
  apply parity_congr
  intro i hi
  apply parity_congr
  intro j hj
  rw [sym j (b hj) i (a hi),Bool.and_assoc,Bool.and_comm (x i),Bool.and_assoc]

def residual (M : Matrix) (p : List Nat) (C : Matrix) : Matrix :=
  fun i j => M i j ^^ dot M p (C i) j

def Elim (M : Matrix) (p : List Nat) (C : Matrix) : Prop :=
  ∀ i, ∀ j ∈ p, dot M p (C i) j = M i j

theorem Full.eliminate (base : Full M p) (nd : p.Nodup) : ∃ C, Elim M p C :=
  ⟨fun i => Classical.choose (base.solve nd (M i)),
    fun i => Classical.choose_spec (base.solve nd (M i))⟩

theorem Elim.zero (h : Elim M p C) (i : Nat) (hj : j ∈ p) :
    residual M p C i j = false := by
  rw [residual,h i j hj,Bool.xor_self]

theorem Elim.symm (h : Elim M p C) (sym : Symm M l) (sub : p ⊆ l) :
    Symm (residual M p C) l := by
  intro i hi j hj
  have cross (a b : Nat) :
      Chords.parity p (fun k => dot M p (C a) k && C b k) = dot M p (C b) a :=
    parity_congr (fun k hk => by rw [h a k hk])
  have eq := dot_symm sym sub sub (C i) (C j)
  rw [cross,cross] at eq
  rw [residual,residual,sym i hi j hj,eq]

theorem residual_eq (C : Matrix) (sym : Symm M l) (sub : p ⊆ l) (small : q ⊆ l)
    {x : Bits} (solved : ∀ i ∈ p, dot M q x i = false) (i : Nat) :
    dot (residual M p C) q x i = dot M q x i := by
  have vanish := dot_symm sym sub small (C i) x
  have z : Chords.parity p (fun j => dot M q x j && C i j) = false :=
    parity_zero (fun j hj => by simp [solved j hj])
  rw [z] at vanish
  unfold dot
  simp only [residual,xor_and,parity_xor,vanish,Bool.xor_false]

private theorem masked (M : Matrix) (p l : List Nat) (x : Bits) (i : Nat) :
    dot M l (fun j => if j ∈ p then x j else false) i =
      dot M (l.filter fun j => decide (j ∈ p)) x i := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    unfold dot at ih ⊢
    rw [Chords.parity,ih]
    by_cases m : a ∈ p <;> simp [m,Chords.parity]

theorem Full.spans (base : Full M p) (nd : l.Nodup) (np : p.Nodup) (sub : p ⊆ l)
    (forced : ∀ x : Bits, (∀ i ∈ p, dot M l x i = false) → Kernel M l x) : Spans M l p := by
  intro x
  obtain ⟨z,correct⟩ := base.solve np (dot M l x)
  let y : Bits := fun j => if j ∈ p then z j else false
  have perm : (l.filter fun j => decide (j ∈ p)).Perm p := by
    apply (List.perm_ext_iff_of_nodup (List.Nodup.sublist (List.filter_sublist ..) nd) np).mpr
    intro i
    simp only [List.mem_filter,decide_eq_true_eq]
    exact ⟨And.right,fun m => ⟨sub m,m⟩⟩
  refine ⟨fun i => x i ^^ y i,forced _ ?_,fun i _ m => by simp [y,m]⟩
  intro i hi
  have eq : dot M l y i = dot M p z i :=
    (masked M p l z i).trans (parity_perm perm _)
  rw [dot_add,eq,correct i hi,Bool.xor_self]

end Qwe.Rauzy.Inversion
