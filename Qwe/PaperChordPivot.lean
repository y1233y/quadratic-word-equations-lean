import Qwe.PaperChordCount
/-! §8.3. A nonzero diagonal is a symmetric pivot. If every
two-by-two principal minor of the residual vanishes, the residual
is the outer product of its diagonal with itself. -/
namespace Qwe.Chords.Diagram
variable {n d : Nat} (D : Diagram n)

def form (u x : Bits n) : Bool :=
  parity (List.finRange n) (fun f => u f && x f)

private theorem fibre_bound (ker : Exactly D.Kernel (2^d)) (key : Bits n → Bool × Bool)
    (dif : ∀ x y, key x = key y → D.Kernel (fun e => x e ^^ y e)) :
    n ≤ d+2 := by
  classical
  let pick := fun b => if h : ∃ y, key y = b then Classical.choose h else fun _ => false
  have section' (x : Bits n) : key (pick (key x)) = key x := by
    have h : ∃ y, key y = key x := ⟨x,rfl⟩
    simp only [pick,dite_eq_left h]
    exact Classical.choose_spec h
  let pack (x : Bits n) :=
    ((key x).1,(key x).2, fun e => x e ^^ pick (key x) e)
  have inj (x : Bits n) (_ : True) (y : Bits n) (_ : True) (eq : pack x = pack y) : x = y := by
    obtain ⟨a,b⟩ := Prod.mk.inj eq
    obtain ⟨c,k⟩ := Prod.mk.inj b
    have e : key x = key y := Prod.ext a c
    funext i
    have h := congrFun k i
    simp only [e] at h
    revert h
    cases x i <;> cases y i <;> cases pick (key y) i <;> decide
  have le := (count_vectors n).injects ker.bit.bit pack
    (fun x _ => dif _ _ (section' x).symm) inj
  have sz : 2^n ≤ 2^(d+2) := by
    rwa [Nat.pow_succ,Nat.pow_succ,Nat.mul_two,Nat.mul_two]
  exact Nat.le_of_not_gt fun gt => Nat.not_lt_of_ge sz (Nat.pow_lt_pow_right (by decide) gt)

/-- Two generating columns force nullity at least n−2. -/
theorem two_outer (ker : Exactly D.Kernel (2^d)) (u v : Bits n)
    (outer : ∀ i j, D.H i j = ((u i && u j) ^^ (v i && v j))) :
    n ≤ d+2 := by
  have scale (w z : Bits n) (i : Fin n) :
      parity (List.finRange n) (fun j => w i && w j && z j) = (form w z && w i) := by
    rw [form,← parity_and]
    apply parity_congr
    intro j _
    rw [Bool.and_assoc,Bool.and_comm]
  have row (i : Fin n) (z : Bits n) :
      D.dot z i = ((form u z && u i) ^^ (form v z && v i)) := by
    simp only [dot,outer,xor_and,parity_xor,scale]
  apply D.fibre_bound ker (fun x => (form u x,form v x))
  intro x y eq i
  obtain ⟨a,b⟩ := Prod.mk.inj eq
  have e : D.dot x i = D.dot y i := by rw [row,row,a,b]
  simpa only [dot,and_xor,parity_xor] using
    (show (D.dot x i ^^ D.dot y i) = false by rw [e,Bool.xor_self])

def schur (p i j : Fin n) : Bool := D.H i j ^^ (D.H i p && D.H p j)

theorem schur_symm (p i j : Fin n) : D.schur p i j = D.schur p j i := by
  rw [schur,schur,D.symmetric i j,D.symmetric i p,D.symmetric p j,Bool.and_comm]

theorem pivot_pair (ker : Exactly D.Kernel (2^d)) (large : d+3 ≤ n)
    (p : Fin n) (pivot : D.H p p = true) :
    ∃ i j, i ≠ j ∧ i ≠ p ∧ j ≠ p ∧
      D.schur p i j ≠ (D.schur p i i && D.schur p j j) := by
  have found : ∃ i j, D.schur p i j ≠ (D.schur p i i && D.schur p j j) := by
    apply Classical.byContradiction
    intro h
    have prod (i j) : D.schur p i j = (D.schur p i i && D.schur p j j) :=
      Classical.byContradiction fun ne => h ⟨i,j,ne⟩
    have le := D.two_outer ker (fun i => D.H i p) (fun i => D.schur p i i) (by
      intro i j
      rw [←prod,schur,D.symmetric p j,Bool.xor_left_comm]
      simp)
    omega
  obtain ⟨i,j,diff⟩ := found
  have zero (a : Fin n) : D.schur p a p = false := by simp [schur,pivot]
  refine ⟨i,j,?_,?_,?_,diff⟩
  · rintro rfl; exact diff (by simp)
  · rintro rfl
    exact diff (by rw [D.schur_symm i i j,zero,zero,Bool.false_and])
  · rintro rfl
    exact diff (by rw [zero,zero,Bool.and_false])

theorem crossing (ker : Exactly D.Kernel (2^d)) (large : d < n)
    (diag : ∀ e, D.same e = false) : ∃ i j, i ≠ j ∧ D.H i j = true := by
  apply Classical.byContradiction
  intro h
  have zero (i j) : D.H i j = false := by
    by_cases e : i = j
    · subst j; simp [H,diag]
    exact Bool.eq_false_iff.mpr fun one => h ⟨_,_,e,one⟩
  have all : D.Kernel = fun _ => True := by
    funext x
    apply propext
    exact ⟨fun _ => trivial,fun _ i => parity_zero (by simp [zero])⟩
  rw [all] at ker
  have := (Nat.pow_right_inj (a := 2) (by decide)).mp (ker.unique (count_vectors n))
  omega
end Qwe.Chords.Diagram
