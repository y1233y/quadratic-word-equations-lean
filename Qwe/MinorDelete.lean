import Qwe.Pivot
import Qwe.PromoteMatrix

/-! A principal minor loses at most two pivots when one name is
deleted. If the remaining matrix is singular, remove one more index
from the support of a nonzero kernel vector. -/
namespace Qwe.Rauzy.Inversion
open Chords
variable {M : Matrix} {l p q : List Nat} {a b : Nat}

private theorem vanish_at (f : Full M (a::p)) (miss : a ∉ p) {x : Bits}
    (k : Kernel M p x) (z : dot M p x a = false) : ∀ j ∈ p, x j = false := by
  let y : Bits := fun i => if i = a then false else x i
  have eq (j : Nat) (m : j ∈ p) : y j = x j := by
    have ne : j ≠ a := fun e => miss (e ▸ m)
    exact ite_eq_right ne
  have big : Kernel M (a::p) y := by
    intro i h
    change (M i a && y a ^^ dot M p y i) = false
    have h0 : y a = false := ite_eq_left rfl
    have same : dot M p y i = dot M p x i :=
      parity_congr (fun j hit => by rw [eq j hit])
    rw [h0,Bool.and_false,Bool.false_xor,same]
    rcases List.mem_cons.mp h with rfl|m
    · exact z
    · exact k i m
  exact fun j m => (eq j m).symm.trans (f y big j (List.mem_cons_of_mem _ m))

private theorem second_drop (f : Full M (a::b::q)) (sym : Symm M (b::q))
    (na : a ∉ b::q) (nb : b ∉ q) {x : Bits}
    (k : Kernel M (b::q) x) (nz : x b = true) : Full M q := by
  have pivot : dot M (b::q) x a = true := by
    cases eq : dot M (b::q) x a with
    | true => rfl
    | false => exact Bool.noConfusion (nz.symm.trans (vanish_at f na k eq b List.mem_cons_self))
  intro y ky j mj
  have extra : dot M q y b = false := by
    have e := dot_symm (p := b::q) (q := q) sym (List.Subset.refl _)
      (fun _ m => List.mem_cons_of_mem _ m) x y
    have left := parity_zero (l := q) (f := fun i => dot M (b::q) x i && y i)
      (fun i m => by simp [k i (List.mem_cons_of_mem _ m)])
    have right := parity_zero (l := q) (f := fun i => dot M q y i && x i)
      (fun i m => by simp [ky i m])
    rw [left,Chords.parity,right,nz,Bool.and_true,Bool.xor_false] at e
    exact e.symm
  let z : Bits := fun i => if i = b then false else y i
  have eq (i : Nat) (m : i ∈ q) : z i = y i :=
    ite_eq_right (fun e : i = b => nb (e ▸ m))
  have zb : z b = false := ite_eq_left rfl
  have kz : Kernel M (b::q) z := by
    intro i m
    change (M i b && z b ^^ dot M q z i) = false
    have same : dot M q z i = dot M q y i :=
      parity_congr (fun j hit => by rw [eq j hit])
    rw [zb,Bool.and_false,Bool.false_xor,same]
    rcases List.mem_cons.mp m with rfl|mem
    · exact extra
    · exact ky i mem
  cases hit : dot M (b::q) z a with
  | false => exact (eq j mj).symm.trans (vanish_at f na kz hit j (List.mem_cons_of_mem _ mj))
  | true =>
    have zero : Kernel M (b::q) (fun i => z i ^^ x i) :=
      fun i m => by rw [dot_add,kz i m,k i m]; rfl
    have e := vanish_at f na zero (by rw [dot_add,hit,pivot]; rfl) b List.mem_cons_self
    simp [nz,zb] at e

theorem Full.drop_one (f : Full M (a::p)) (sym : Symm M (a::p)) (nd : (a::p).Nodup) :
    ∃ q, q ⊆ p ∧ q.Nodup ∧ Full M q ∧ p.length ≤ q.length + 1 := by
  obtain ⟨na,np⟩ := List.nodup_cons.mp nd
  by_cases small : Full M p
  · exact ⟨p,List.Subset.refl _,np,small,by omega⟩
  classical
  have witness : ∃ x, Kernel M p x ∧ ∃ b ∈ p, x b = true := by
    apply Classical.byContradiction
    exact fun h => small (fun x k b m => Bool.eq_false_iff.mpr (fun e => h ⟨x,k,b,m,e⟩))
  obtain ⟨x,k,b,m,nz⟩ := witness
  obtain ⟨u,w,rfl⟩ := List.append_of_mem m
  have perm : (u ++ b::w).Perm (b::(u ++ w)) := List.perm_middle
  have d := List.nodup_cons.mp (perm.nodup np)
  have moved : Kernel M (b::(u++w)) x := fun i hi =>
    (parity_perm perm.symm _).trans (k i (perm.mem_iff.mpr hi))
  have ss : Symm M (b::(u++w)) := fun i hi j hj =>
    sym i (List.mem_cons_of_mem _ (perm.mem_iff.mpr hi)) j
      (List.mem_cons_of_mem _ (perm.mem_iff.mpr hj))
  have fq := second_drop (f.perm (.cons _ perm)) ss (fun m => na (perm.mem_iff.mpr m))
    d.1 moved nz
  exact ⟨_,fun _ m => perm.mem_iff.mpr (List.mem_cons_of_mem _ m),d.2,fq,
    Nat.le_of_eq perm.length_eq⟩

end Qwe.Rauzy.Inversion
