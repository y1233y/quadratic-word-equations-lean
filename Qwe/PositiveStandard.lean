import Qwe.PositiveWalk

/-! Standardization of irreducible positive pairs. The budget decreases
with the sum of the lengths strictly after the opposite heads. -/
namespace Qwe.Rauzy.Plain
variable {x y k : Nat} {u v w z a b c d r s t : Row}

private theorem included (h : Basic (x::(a ++ y::c)) (y::(b ++ x::d)))
    (sep : ∀ i ∈ b, i ∉ c) : (y::(b ++ [x])) ⊆ x::(a ++ [y]) := by
  intro i m
  simp at m ⊢
  rcases m with rfl | m | rfl
  · exact .inr (.inr rfl)
  · have n := h.perm.mem_iff.mpr (List.mem_cons_of_mem _ (List.mem_append_left _ m))
    simp only [List.mem_cons,List.mem_append] at n
    exact n.imp id (fun q => q.imp id (fun r => r.resolve_right (sep i m)))
  · exact .inl rfl

private theorem arrange (fuel : Nat)
    (h : Basic (x::(a ++ y::c)) (y::(b ++ x::d)))
    (n : NoSplit (x::(a ++ y::c)) (y::(b ++ x::d))) (bound : c.length+d.length ≤ fuel) :
    ∃ w z, StdForm w z ∧ Walk fuel (x::(a ++ y::c)) (y::(b ++ x::d)) w z := by
  induction fuel using Nat.strongRecOn generalizing a b c d x y with
  | ind fuel ih =>
  by_cases top : ∃ i, i ∈ b ∧ i ∈ c
  · obtain ⟨i,ib,ic⟩ := top
    obtain ⟨b₁,b₂,rfl⟩ := List.mem_iff_append.mp ib
    obtain ⟨c₁,c₂,rfl⟩ := List.mem_iff_append.mp ic
    have one : Walk 1 (x::(a ++ y::(c₁ ++ i::c₂))) (y::((b₁ ++ i::b₂) ++ x::d))
        (x::((a ++ y::c₁) ++ i::c₂)) (i::((b₂ ++ y::b₁) ++ x::d)) := by
      simpa using Walk.top x (a ++ y::(c₁ ++ i::c₂)) (y::b₁) (i::b₂) d
    have le : c₂.length + d.length < fuel := by simp at bound; omega
    obtain ⟨w,z,std,go⟩ := ih (c₂.length+d.length) le (one.basic h) (one.ns h n) (Nat.le_refl _)
    exact ⟨w,z,std,(one.join go).mono (by omega)⟩
  by_cases bot : ∃ i, i ∈ a ∧ i ∈ d
  · obtain ⟨i,ia,id⟩ := bot
    obtain ⟨a₁,a₂,rfl⟩ := List.mem_iff_append.mp ia
    obtain ⟨d₁,d₂,rfl⟩ := List.mem_iff_append.mp id
    have one : Walk 1 (x::((a₁ ++ i::a₂) ++ y::c)) (y::(b ++ x::(d₁ ++ i::d₂)))
        (i::((a₂ ++ x::a₁) ++ y::c)) (y::((b ++ x::d₁) ++ i::d₂)) := by
      simpa using Walk.bottom y (b ++ x::(d₁ ++ i::d₂)) (x::a₁) (i::a₂) c
    have le : c.length + d₂.length < fuel := by simp at bound; omega
    obtain ⟨w,z,std,go⟩ := ih (c.length+d₂.length) le (one.basic h) (one.ns h n) (Nat.le_refl _)
    exact ⟨w,z,std,(one.join go).mono (by omega)⟩
  have sub := included h (fun i m hit => top ⟨i,m,hit⟩)
  have sup := included h.flip (fun i m hit => bot ⟨i,m,hit⟩)
  have eq : x::(a ++ y::c) = (x::(a ++ [y])) ++ c := by simp
  have eq' : y::(b ++ x::d) = (y::(b ++ [x])) ++ d := by simp
  have p := List.perm_ext_iff_of_nodup (List.nodup_append.mp (eq ▸ h.nodup)).1
    (List.nodup_append.mp (eq' ▸ h.flip.nodup)).1 |>.mpr (fun _ => ⟨@sup _,@sub _⟩)
  have e := n _ _ _ _ eq eq' p (by simp)
  have f := NoSplit.flip n h _ _ _ _ eq' eq p.symm (by simp)
  subst c d
  exact ⟨_,_,⟨x,y,a,b,rfl,rfl⟩,.stay⟩


theorem standardize (h : Basic u v) (n : NoSplit u v) (size : 2 ≤ u.length) :
    ∃ w z, StdForm w z ∧ Walk (2 * u.length) u v w z := by
  obtain ⟨x,u,rfl⟩ := List.exists_cons_of_ne_nil (show u ≠ [] by intro e; simp [e] at size)
  obtain ⟨y,v,rfl⟩ := List.exists_cons_of_ne_nil
    (show v ≠ [] by intro e; have := h.perm.length_eq; simp [e] at this)
  have ne : x ≠ y := by
    intro e; subst y
    have r := n [x] [x] u v rfl rfl .rfl (by simp)
    simp [r] at size
  obtain ⟨a,c,rfl⟩ := List.mem_iff_append.mp
    ((List.mem_cons.mp (h.perm.mem_iff.mpr List.mem_cons_self)).resolve_left ne.symm)
  obtain ⟨b,d,rfl⟩ := List.mem_iff_append.mp
    ((List.mem_cons.mp (h.perm.mem_iff.mp List.mem_cons_self)).resolve_left ne)
  apply arrange _ h n
  have eq := h.perm.length_eq
  simp at eq ⊢
  omega

theorem Walk.last (p : Walk k u v w z) :
    u.getLast? = w.getLast? ∧ v.getLast? = z.getLast? := by
  induction p with
  | stay => exact ⟨rfl,rfl⟩
  | top x t a b c | bottom x t a b c =>
    have eq : ∃ i, (x::c).getLast? = some i := by
      exact ⟨_,List.getLast?_eq_some_getLast (List.cons_ne_nil _ _)⟩
    obtain ⟨i,e⟩ := eq
    simp [List.getLast?_append,e]
  | join _ _ l r => exact ⟨l.1.trans r.1,l.2.trans r.2⟩

theorem StdForm.align (p : Walk k (x :: (a ++ [y])) (y :: (b ++ [x])) w z)
    (e : StdForm w z) : ∃ c d, w = x :: (c ++ [y]) ∧ z = y :: (d ++ [x]) := by
  obtain ⟨l,r,c,d,rfl,rfl⟩ := e
  have eq := p.last
  simp only [←List.cons_append,List.getLast?_append,List.getLast?_singleton,Option.or,Option.some.injEq] at eq
  obtain ⟨rfl,rfl⟩ := eq
  exact ⟨_,_,rfl,rfl⟩

end Qwe.Rauzy.Plain
