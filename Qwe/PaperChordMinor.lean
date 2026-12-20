import Qwe.PaperChordPivot
/-! The principal submatrices needed in §§8.3 and 10.3.
All computations use the chord matrix, including its traversal
diagonal, with no test on the signed permutation matrix. -/
namespace Qwe.Chords.Diagram
variable {n m r d : Nat} (D : Diagram n)

def Regular := ∀ x, D.Kernel x → ∀ e, x e = false

theorem regular_iff_one (count : Exactly D.Coloring (2^r)) : D.Regular ↔ r = 1 := by
  constructor
  · intro reg
    have singleton : Exactly D.Kernel (2^0) := by
      refine ⟨[fun _ => false], by simp,fun x => ?_,rfl⟩
      simp only [List.mem_singleton]
      exact ⟨fun h => h.symm ▸ D.zero_kernel,fun h => funext (reg x h)⟩
    exact D.nullity count singleton
  · rintro rfl
    obtain ⟨_,l,_,all,sz⟩ := D.nullity_of_count count
    change l.length = 1 at sz
    obtain ⟨b,rfl⟩ := List.length_eq_one_iff.mp sz
    have zero := List.mem_singleton.mp ((all _).mpr D.zero_kernel)
    intro x h
    rw [(List.mem_singleton.mp ((all _).mpr h)).trans zero.symm]
    exact fun _ => rfl

-- Eliminate the pivot coordinate from one of the two remaining rows.
private theorem eliminate_row (u v w a b x y z : Bool)
    (pivot : (x ^^ ((u && y) ^^ (v && z))) = false)
    (row : ((w && x) ^^ ((a && y) ^^ (b && z))) = false) :
    (((a ^^ (w && u)) && y) ^^ ((b ^^ (w && v)) && z)) = false := by
  revert u v w a b x y z
  decide +kernel

private theorem regular_two (a b c y z : Bool) (inv : b ≠ (a && c))
    (s : ((a && y) ^^ (b && z)) = false)
    (t : ((b && y) ^^ (c && z)) = false) :
    y = false ∧ z = false := by
  revert a b c y z
  decide +kernel

private theorem pivot_kernel (u v a b c x y z : Bool)
    (inv : (b ^^ (u && v)) ≠ ((a ^^ (u && u)) && (c ^^ (v && v))))
    (r : (x ^^ ((u && y) ^^ (v && z))) = false)
    (s : ((u && x) ^^ ((a && y) ^^ (b && z))) = false)
    (t : ((v && x) ^^ ((b && y) ^^ (c && z))) = false) :
    x = false ∧ y = false ∧ z = false := by
  have i := eliminate_row u v u a b x y z r s
  have j := eliminate_row u v v b c x y z r t
  rw [Bool.and_comm v u] at j
  obtain ⟨hy,hz⟩ := regular_two _ _ _ y z inv i j
  exact ⟨by simpa [hy,hz] using r,hy,hz⟩

def triple (p i j : Fin n) (a : Fin 3) :=
  if a=0 then p else if a=1 then i else j

theorem triple_regular (p i j : Fin n)
    (inj : ∀ a b, triple p i j a = triple p i j b → a = b)
    (pivot : D.H p p = true)
    (inv : D.schur p i j ≠ (D.schur p i i && D.schur p j j)) :
    (D.restrict (triple p i j) inj).Regular := by
  intro x h a
  have t := h 0
  have u := h 1
  have v := h 2
  have e : List.finRange 3 = [0,1,2] := by decide
  simp only [dot,e,parity,D.principal _ inj] at t u v
  have x0 : triple p i j 0 = p := rfl
  have x1 : triple p i j 1 = i := rfl
  have x2 : triple p i j 2 = j := rfl
  simp only [x0,x1,x2,pivot,D.symmetric i p,D.symmetric j p,D.symmetric j i,
    Bool.true_and,Bool.xor_false] at t u v
  simp only [schur,D.symmetric i p,D.symmetric j p] at inv
  obtain ⟨a0,a1,a2⟩ := pivot_kernel _ _ _ _ _ _ _ _ inv t u v
  rcases (show a=0 ∨ a=1 ∨ a=2 by omega) with rfl|rfl|rfl <;> assumption

theorem twist (ker : Exactly D.Kernel (2^d)) (high : d+3 ≤ n)
    (p : Fin n) (same : D.same p = true) :
    ∃ f : Fin 3 → Fin n, ∃ h : ∀ a b, f a = f b → a = b,
      f 0 = p ∧ (D.restrict f h).Regular := by
  have diag : D.H p p = true := by simp [H,same]
  obtain ⟨i,j,ne,ni,nj,inv⟩ := D.pivot_pair ker high p diag
  have inj : ∀ a b, triple p i j a = triple p i j b → a = b := by
    intro a b eq
    simp only [triple] at eq
    repeat' first | split at eq | omega
  exact ⟨_,inj,rfl,D.triple_regular p i j inj diag inv⟩

def pair (i j : Fin n) (a : Fin 2) := if a = 0 then i else j

theorem alternating_pair (ker : Exactly D.Kernel (2^d)) (high : d < n)
    (diag : ∀ e, D.same e = false) :
    ∃ f : Fin 2 → Fin n, ∃ h : ∀ a b, f a = f b → a = b,
       D.H (f 0) (f 1) = true ∧ (D.restrict f h).Regular := by
  obtain ⟨i,j,ne,cross⟩ := D.crossing ker high diag
  have inj : ∀ a b, pair i j a = pair i j b → a = b := by
    intro a b eq
    simp only [pair] at eq
    split at eq <;> split at eq <;> omega
  refine ⟨_,inj,cross,?_⟩
  intro x h a
  have t := h 0
  have u := h 1
  have e : List.finRange 2 = [0,1] := by decide
  have x0 : pair i j 0 = i := rfl
  have x1 : pair i j 1 = j := rfl
  have dd (b : Fin n) : D.H b b = false := by simp [H,diag]
  simp only [dot,e,parity,D.principal _ inj,x0,x1,D.symmetric j i,cross,dd,
    Bool.true_and,Bool.false_and,Bool.false_xor,Bool.xor_false] at t u
  rcases (show a=0 ∨ a=1 by omega) with rfl|rfl <;> assumption

theorem singleton (p : Fin n) (same : D.same p = true) :
    (D.restrict (fun _ : Fin 1 => p) (by intro a b _; exact Subsingleton.elim _ _)).Regular := by
  intro x h i
  have e : List.finRange 1 = [i] := by
    have h0 : i = 0 := Subsingleton.elim _ _
    rw [h0]
    decide
  have y := h i
  simpa [dot,e,parity,H,restrict,same] using y

end Qwe.Chords.Diagram
