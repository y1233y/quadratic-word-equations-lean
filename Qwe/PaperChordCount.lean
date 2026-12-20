import Qwe.CircuitCount
import Qwe.InvColorParity

/-! §6.3. Finite bit assignments, the size of the binary kernel and
the exact rank identity. Here the dimension of a finite binary space is
specified by its cardinality, as in the counting argument in the paper. -/
namespace Qwe.Chords
variable {α β : Type} {p : α → Prop} {q : β → Prop} {k m n r : Nat}

theorem Exactly.transport (h : Exactly p k) (f : α → β)
    (inj : ∀ x, p x → ∀ y, p y → f x = f y → x = y)
    (spec : ∀ b, q b ↔ ∃ a, p a ∧ f a = b) : Exactly q k := by
  obtain ⟨l,nd,cover,sz⟩ := h
  refine ⟨l.map f,List.pairwise_map.mpr ?_,?_,by rwa [List.length_map]⟩
  · exact List.Pairwise.imp_of_mem (fun ha hb ne e =>
      ne (inj _ ((cover _).mp ha) _ ((cover _).mp hb) e)) nd
  · intro b
    simp only [List.mem_map,cover,spec]

theorem Exactly.injects (s : Exactly p k) (t : Exactly q m) (f : α → β)
    (into : ∀ x, p x → q (f x))
    (inj : ∀ x, p x → ∀ y, p y → f x = f y → x = y) : k ≤ m := by
  obtain ⟨l,nd,cover,rfl⟩ := s
  obtain ⟨u,_,all,rfl⟩ := t
  have d : (l.map f).Nodup := List.pairwise_map.mpr
    (List.Pairwise.imp_of_mem (fun ha hb ne e =>
      ne (inj _ ((cover _).mp ha) _ ((cover _).mp hb) e)) nd)
  rw [←List.length_map (f := f)]
  apply d.length_le_of_subset
  intro x hx
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hx
  exact (all _).mpr (into _ ((cover _).mp ha))

theorem Exactly.bit (h : Exactly p k) :
    Exactly (fun z : Bool × α => p z.2) (k+k) := by
  obtain ⟨l,nd,cover,rfl⟩ := h
  have n (b : Bool) : (l.map (Prod.mk b)).Nodup :=
    List.Pairwise.map _ (fun _ _ ne e => ne (Prod.mk.inj e).2) nd
  refine ⟨l.map (Prod.mk false) ++ l.map (Prod.mk true),
    List.nodup_append.mpr ⟨n _,n _,?_⟩,?_,by simp⟩
  · intro a ha b hb e
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp ha
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp hb
    exact Bool.noConfusion (Prod.mk.inj e).1
  · rintro ⟨b,x⟩
    cases b <;> simp [cover]

def Supported (l : List α) (x : α → Bool) := ∀ i, i ∉ l → x i = false

theorem count_bits (l : List α) (nd : l.Nodup) : Exactly (Supported l) (2^l.length) := by
  classical
  induction l with
  | nil =>
    refine ⟨[fun _ => false],by simp,fun x => ?_,rfl⟩
    simp [Supported,funext_iff]
  | cons a l ih =>
    obtain ⟨fresh,nd⟩ := List.nodup_cons.mp nd
    let extend := fun (z : Bool × (α → Bool)) (i : α) => if i = a then z.1 else z.2 i
    rw [List.length_cons,Nat.pow_succ,Nat.mul_two]
    refine (ih nd).bit.transport extend ?_ ?_
    · rintro ⟨b,x⟩ hx ⟨c,y⟩ hy eq
      apply Prod.ext
      · simpa [extend] using congrFun eq a
      · funext i
        by_cases e : i = a
        · subst i
          exact (hx _ fresh).trans (hy _ fresh).symm
        · simpa only [extend,ite_eq_right e] using congrFun eq i
    · intro x
      constructor
      · intro h
        refine ⟨(x a,fun i => if i = a then false else x i),?_,?_⟩
        · intro i hi
          by_cases e : i = a
          · simp [e]
          · simp [e,h i (by simp [hi,e])]
        · funext i
          by_cases e : i = a <;> simp [extend,e]
      · rintro ⟨⟨b,y⟩,hy,rfl⟩ i hi
        simp only [List.mem_cons,not_or] at hi
        obtain ⟨ne,fresh'⟩ := hi
        exact (ite_eq_right ne).trans (hy i fresh')

theorem count_vectors (n : Nat) : Exactly (fun _ : Bits n => True) (2^n) := by
  have h : Supported (List.finRange n) = (fun _ => True) := by
    funext x; simp [Supported]
  simpa [h] using count_bits (List.finRange n) (List.nodup_finRange n)

namespace Diagram
variable (D : Diagram n)

/-- The finite kernel has a definite cardinality even before the
cycle count has been supplied. -/
theorem ker_finite : ∃ k, Exactly D.Kernel k := by
  classical
  obtain ⟨l,nd,all,_⟩ := count_vectors n
  exact ⟨_,l.filter (fun x => decide (D.Kernel x)),List.Pairwise.filter _ nd,
    by simp [all],rfl⟩

theorem zero_kernel : D.Kernel (fun _ => false) := by
  intro i
  exact parity_zero (by simp)

theorem nullity_of_count (cycles : Exactly D.Coloring (2^r)) :
    0 < r ∧ Exactly D.Kernel (2^(r-1)) := by
  obtain ⟨k,ker⟩ := D.ker_finite
  have eq := cycles.unique (D.double ker)
  cases r with
  | zero => simp at eq; omega
  | succ r =>
    rw [Nat.pow_succ,Nat.mul_two] at eq
    exact ⟨Nat.succ_pos _,by rwa [Nat.succ_sub_one,show 2^r=k by omega]⟩

theorem rank_formula (cycles : Exactly D.Coloring (2^r)) {base : Nat} (pos : 0 < base) :
    ∃ d, Exactly D.Kernel (2^d) ∧ d ≤ n ∧ r = d+1 ∧
      (n-d) + (base-1) = (base+n-r) := by
  obtain ⟨_,ker⟩ := D.nullity_of_count cycles
  have sz := ker.injects (count_vectors n) id (by simp) (by simp)
  have small : r-1 ≤ n :=
    Nat.le_of_not_gt fun gt => Nat.not_lt_of_ge sz (Nat.pow_lt_pow_right (by decide) gt)
  exact ⟨_,ker,small,D.nullity cycles ker,by omega⟩

end Diagram
end Qwe.Chords
