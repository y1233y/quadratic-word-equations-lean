import Qwe.FiveSixRows

/-! Boolean checks for the two matrix certificates. A singular six-name
input is excluded with an explicit nonzero kernel vector. At a five-name
minor we check every bit assignment on the five named coordinates. -/
namespace Qwe.Rauzy.Promote.Check
open Inversion

def assignments : List Nat → List Bits
  | [] => [fun _ => false]
  | i :: l =>
    (assignments l).flatMap fun y =>
      [fun k => if k = i then false else y k,fun k => if k = i then true else y k]

theorem assignments_cover (l : List Nat) (x : Bits) :
    ∃ y ∈ assignments l, ∀ j ∈ l, y j = x j := by
  induction l with
  | nil => exact ⟨_,List.mem_cons_self,by simp⟩
  | cons i l ih =>
    obtain ⟨y,h,eq⟩ := ih
    refine ⟨fun j => if j = i then x i else y j,List.mem_flatMap.mpr ⟨y,h,?_⟩,?_⟩
    · cases x i <;> simp
    · intro j hj
      by_cases same : j = i
      · simp [same]
      · simp [same,eq j ((List.mem_cons.mp hj).resolve_left same)]

private theorem agree (M : Matrix) (l : List Nat) (x y : Bits) (i : Nat)
    (eq : ∀ j ∈ l, y j = x j) : dot M l y i = dot M l x i := by
  induction l with
  | nil => rfl
  | cons j l ih =>
    have rest := ih (fun k hk => eq k (List.mem_cons_of_mem _ hk))
    change (M i j && y j ^^ dot M l y i) = (M i j && x j ^^ dot M l x i)
    rw [rest,eq j List.mem_cons_self]

def nonzeroKernel (M : Matrix) (l : List Nat) (x : Bits) :=
  l.any x && l.all fun i => !(dot M l x i)

def nonsingular (M : Matrix) (l : List Nat) :=
  (assignments l).all fun x => !(nonzeroKernel M l x)

variable {M : Matrix} {l : List Nat} {x : Bits}

private theorem isKernel :
    nonzeroKernel M l x = true ↔ (∃ i ∈ l, x i = true) ∧ Kernel M l x := by
  simp only [nonzeroKernel,Bool.and_eq_true,List.any_eq_true,List.all_eq_true,
    Bool.not_eq_true',Kernel]

theorem singular (e : nonzeroKernel M l x = true) : ¬Full M l := by
  obtain ⟨⟨i,m,hi⟩,k⟩ := isKernel.mp e
  intro h
  exact Bool.noConfusion (hi.symm.trans (h x k i m))

theorem nonsingular_ok (all : nonsingular M l = true) : Full M l := by
  intro z h i hi
  obtain ⟨y,hy,eq⟩ := assignments_cover l z
  have check := List.all_eq_true.mp all y hy
  have kernel : Kernel M l y := by
    intro k hk
    rw [agree M l z y k eq]
    exact h k hk
  cases he : z i
  · rfl
  · have e := (isKernel (x := y)).mpr ⟨⟨i,hi,(eq i hi).trans he⟩,kernel⟩
    rw [e] at check
    contradiction

end Qwe.Rauzy.Promote.Check
