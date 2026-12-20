import Qwe.PromoteDefs
import Qwe.InvColorParity
import Qwe.SelectGraph

/-! Principal submatrices of the signed inversion matrix. -/
namespace Qwe.Rauzy.Inversion
open Select

variable {s t : State} {i j : Nat} {p q : List Nat} {M N : Matrix}

theorem symmetric (v : Proper s) : Symm (mat s) (names s.1) := by
  intro i hi j hj
  by_cases e : i = j
  · rw [e]
  have a := u_ne (s := s) hi hj e
  have b := v_ne v hi hj e
  rw [mat,mat,ite_eq_right e,ite_eq_right (Ne.symm e)]
  by_cases u : U s i < U s j <;> by_cases w : V s i < V s j <;>
    simp [u,w,show U s j < U s i ↔ ¬ U s i < U s j by omega,
      show V s j < V s i ↔ ¬ V s i < V s j by omega]

theorem diag (s : State) (i : Nat) : mat s i i = true ↔ Neg s i := by simp [mat,Select.Neg]

theorem edge (v : Proper s) (hi : Mem s i) (hj : Mem s j) (e : i ≠ j) :
    mat s i j = true ↔ Edge s i j := by
  rw [symmetric v i hi j hj,mat,ite_eq_right (Ne.symm e),Edge]
  by_cases u : U s i < U s j <;> by_cases w : V s i < V s j <;> simp [u,w]

theorem Full.perm (h : Full M p) (eq : p.Perm q) : Full M q := by
  intro x hx i hi
  apply h x _ i (eq.mem_iff.mpr hi)
  intro j hj
  exact (Chords.parity_perm eq _).trans (hx j (eq.mem_iff.mp hj))

theorem Full.map {f : Nat → Nat} (h : Full M p)
    (eq : ∀ i ∈ p, ∀ j ∈ p, N (f i) (f j) = M i j) : Full N (p.map f) := by
  intro x hx k hk
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hk
  refine h (x ∘ f) ?_ i hi
  intro j hj
  have same (r : List Nat) (sub : r ⊆ p) : dot N (r.map f) x (f j) = dot M r (x ∘ f) j := by
    induction r with
    | nil => rfl
    | cons y r ih =>
      have e := ih (fun _ m => sub (List.mem_cons_of_mem _ m))
      unfold dot at e ⊢
      rw [List.map_cons,Chords.parity,Chords.parity,eq _ hj y (sub List.mem_cons_self),e]
      rfl
  rw [←same p (List.Subset.refl _)]
  exact hx _ (List.mem_map_of_mem hj)

theorem Full.replace (h : Full M p) (eq : ∀ i ∈ p, ∀ j ∈ p, N i j = M i j) :
    Full N p := by simpa using h.map (N := N) (f := id) eq

end Qwe.Rauzy.Inversion

namespace Qwe.Rauzy.Promote
open Select Inversion
variable {s : State} {i j : Nat}

theorem Shape.ne (h : Shape s i j) : i ≠ j := by
  have := h.up
  rintro rfl
  omega

theorem Shape.nd (v : Proper s) (h : Shape s i j) : [X s,Y s,i,j].Nodup := by
  have d := h.one.1
  have e := h.two.1
  simp [xy v,Ne.symm d.2.1,Ne.symm d.2.2,Ne.symm e.2.1,Ne.symm e.2.2,h.ne]

theorem Shape.sub (v : Proper s) (h : Shape s i j) : [X s,Y s,i,j] ⊆ names s.1 := by
  intro a ha
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with rfl|rfl|rfl|rfl
  · exact x_mem v
  · exact y_mem v
  · exact h.one.1.1
  · exact h.two.1.1

private theorem both_row (v : Proper s) (d : Both s i) :
    mat s (X s) i = true ∧ mat s (Y s) i = true := by
  rw [edge v (x_mem v) d.1.1 (Ne.symm d.1.2.1),
    edge v (y_mem v) d.1.1 (Ne.symm d.1.2.2)]
  have a := u_ne d.1.1 (x_mem v) d.1.2.1
  have b := v_ne v d.1.1 (y_mem v) d.1.2.2
  have low := u_zero v
  have bot := v_zero v
  obtain ⟨_,u,w⟩ := d
  unfold Left at u
  unfold Right at w
  unfold Edge
  omega

private theorem four_bool (a b c d : Bool)
    (x : (b ^^ (c ^^ d)) = false) (y : (a ^^ (c ^^ d)) = false)
    (u : (a ^^ (b ^^ c)) = false) (v : (a ^^ (b ^^ d)) = false) :
    a = false ∧ b = false ∧ c = false ∧ d = false := by
  cases a <;> cases b <;> cases c <;> cases d <;> simp_all

theorem Shape.full (v : Proper s) (h : Shape s i j) :
    Full (mat s) [X s,Y s,i,j] := by
  have xm := x_mem v
  have ym := y_mem v
  have im := h.one.1.1
  have jm := h.two.1.1
  have xx := Bool.eq_false_iff.mpr (mt (diag s _).mp h.first)
  have yy := Bool.eq_false_iff.mpr (mt (diag s _).mp h.second)
  have ii := (diag s _).mpr h.minus
  have jj := (diag s _).mpr h.minus'
  have xy' := (edge v xm ym (xy v)).mpr (heads_edge v)
  obtain ⟨xi,yi⟩ := both_row v h.one
  obtain ⟨xj,yj⟩ := both_row v h.two
  have ij := Bool.eq_false_iff.mpr (mt (edge v im jm h.ne).mp
    (show ¬Edge s i j from fun g => g ⟨fun _ => h.down,fun _ => h.up⟩))
  intro f rows z hz
  have x := rows (X s) (by simp)
  have y := rows (Y s) (by simp)
  have a := rows i (by simp)
  have b := rows j (by simp)
  simp only [dot,Chords.parity,symmetric v _ ym _ xm,symmetric v _ im _ xm,
    symmetric v _ jm _ xm,symmetric v _ im _ ym,symmetric v _ jm _ ym,
    symmetric v _ jm _ im,xx,yy,ii,jj,xy',xi,yi,xj,yj,ij,
    Bool.false_and,Bool.true_and,Bool.xor_false,Bool.false_xor] at x y a b
  obtain ⟨ex,ey,ei,ej⟩ := four_bool _ _ _ _ x y a b
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl <;> assumption

end Qwe.Rauzy.Promote
