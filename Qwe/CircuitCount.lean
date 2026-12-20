import Qwe.Chords
/-! §6.3, counting form of the circuit-nullity equality. -/
namespace Qwe.Chords

/-- The predicate holds on exactly k elements. -/
def Exactly {α : Type} (p : α → Prop) (k : Nat) : Prop :=
  ∃ l : List α, l.Nodup ∧ (∀ x, x ∈ l ↔ p x) ∧ l.length = k

theorem Exactly.unique {α : Type} {p : α → Prop} {k l : Nat}
    (a : Exactly p k) (b : Exactly p l) : k = l := by
  obtain ⟨u,h,hu,rfl⟩ := a
  obtain ⟨v,g,hv,rfl⟩ := b
  exact Nat.le_antisymm (h.length_le_of_subset fun x hx => (hv x).mpr ((hu x).mp hx))
    (g.length_le_of_subset fun x hx => (hu x).mpr ((hv x).mp hx))

namespace Diagram
variable {n : Nat} (D : Diagram n)

theorem double {k : Nat} (kernel : Exactly D.Kernel k) :
    Exactly D.Coloring (k+k) := by
  obtain ⟨xs,nd,all,rfl⟩ := kernel
  let shades (a : Bool) := xs.map fun x => D.shade x a
  have nodup (a : Bool) : (shades a).Nodup := by
    refine List.Pairwise.map _ ?_ nd
    intro x y ne eq
    exact ne ((D.unshade x a).1.symm.trans ((congrArg D.jump eq).trans (D.unshade y a).1))
  refine ⟨shades false ++ shades true,List.nodup_append.mpr ⟨nodup _,nodup _,?_⟩,?_,
    by simp [shades]⟩
  · intro c h b g eq
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp h
    obtain ⟨y,_,rfl⟩ := List.mem_map.mp g
    have := congrFun eq 0
    simp [shade_start] at this
  · intro c
    simp only [shades,List.mem_append,List.mem_map,all]
    constructor
    · rintro (⟨x,h,rfl⟩|⟨x,h,rfl⟩) <;> exact (D.coloring _ _).mpr h
    · intro h
      have eq := D.recover h
      have ok := (D.coloring _ _).mp (eq.symm ▸ h : D.Coloring (D.shade (D.jump c) (c 0)))
      cases e : c 0
      · exact Or.inl ⟨_,ok,by rwa [e] at eq⟩
      · exact Or.inr ⟨_,ok,by rwa [e] at eq⟩

theorem nullity {r d : Nat} (cycles : Exactly D.Coloring (2^r)) (ker : Exactly D.Kernel (2^d)) :
    r = d+1 := by
  have eq := cycles.unique (D.double ker)
  have pow : 2^r = 2^(d+1) := by rw [Nat.pow_succ,Nat.mul_two,eq]
  apply Nat.le_antisymm
  · apply Nat.le_of_not_gt
    intro h
    exact (Nat.ne_of_lt (Nat.pow_lt_pow_right (a := 2) (by decide) h)) pow.symm
  · apply Nat.le_of_not_gt
    intro h
    exact (Nat.ne_of_lt (Nat.pow_lt_pow_right (a := 2) (by decide) h)) pow

theorem rank {r d k : Nat} (pos : 0 < k) (cycles : Exactly D.Coloring (2^r))
    (ker : Exactly D.Kernel (2^d)) :
    n - d = (k+n-r) - (k-1) := by
  have := D.nullity cycles ker
  omega

end Diagram
end Qwe.Chords

namespace Qwe.Chords.Diagram
variable {m n : Nat} (D : Diagram n) (f : Fin m → Fin n)
    (inj : ∀ x y, f x = f y → x = y)

def restrict (inj : ∀ x y, f x = f y → x = y) : Diagram m :=
  ⟨D.lo ∘ f,D.hi ∘ f,D.same ∘ f,fun e => D.ordered (f e),fun e g ne =>
    D.disjoint _ _ (fun eq => ne (inj e g eq))⟩

theorem principal (inj : ∀ x y, f x = f y → x = y) (e g : Fin m) :
    (D.restrict f inj).H e g = D.H (f e) (f g) := by
  by_cases h : e = g
  · subst g; simp [H,restrict]
  · have ne : f e ≠ f g := fun eq => h (inj e g eq)
    rw [H,H,ite_eq_right h,ite_eq_right ne]; rfl
end Qwe.Chords.Diagram
