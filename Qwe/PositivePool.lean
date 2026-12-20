import Qwe.PositiveFamily

/-! Common deletion in a family. The exceptional forms encountered
at each strict decrease cost at most two bits of type information
and three names from the current alphabet. -/
namespace Qwe.Rauzy.Plain
variable {x y k p q i j l n : Nat} {u v w z a b c d r s t : Row}
  {m : Kind} {P Q : Class}

theorem pick_target (h : Basic u v) (f : Form p q u v) (c : Clean u v)
    (ne : ¬Exceptional u v) :
    ∃ j x, Slot u v p j ∧ x ∈ u ∧ x ≠ p ∧ x ≠ q ∧ x ≠ j := by
  obtain ⟨a,b,rfl,rfl⟩ := f
  have pattern : Pattern.Six a b :=
    Classical.byContradiction fun r => ne (Pattern.Core.shape ⟨h,c,r⟩)
  obtain ⟨i,mi,⟨w,mw,d⟩,_⟩ := pattern
  obtain ⟨y,a,rfl⟩ := List.exists_cons_of_ne_nil (show a ≠ [] by intro e; subst a; contradiction)
  obtain ⟨j,slot⟩ := start_slot h
  have name : ∃ x ∈ y::a, x ≠ j := by
    by_cases eq : i = j
    · subst j; exact ⟨w,mw,fun e => d (by subst w; simp [Pattern.Same])⟩
    · exact ⟨i,mi,eq⟩
  obtain ⟨x,m,n⟩ := name
  have mt : x ∈ ((y::a) ++ [q]) := List.mem_append_left _ m
  have xp : x ≠ p := fun e => (List.nodup_cons.mp h.nodup).1 (e ▸ mt)
  have xq : x ≠ q := fun e =>
    (List.nodup_append.mp (List.nodup_cons.mp h.nodup).2).2.2 _ m q List.mem_cons_self e
  exact ⟨j,x,slot,List.mem_cons_of_mem _ mt,xp,xq,n⟩

theorem Family.prepare (f : Family n p q P) (base : P u v)
    (reg : ∀ {a b}, P a b → ¬Exceptional a b) :
    ∃ (x : Nat) (m : Kind), Family (n-1) p q (Plain.children P m p q x) ∧
      (∀ {a b}, P a b → ∃ w z, Reduced m p q x a b w z) := by
  have h := f.valid base
  have shape := f.form base
  by_cases c : Clean u v
  · obtain ⟨j,x,slot,mx,xp,xq,xj⟩ := pick_target h shape c (reg base)
    have mem {a b} (e : P a b) : x ∈ a := (f.perm base e).mem_iff.mp mx
    refine ⟨x,.prescribed j,f.children _ mem,?_⟩
    intro a b e
    have clean : Clean a b := fun i d => c i ((f.same base e i i).mpr d)
    exact reduce_pick (f.valid e) (f.form e) clean (reg e)
      ((f.same base e _ _).mp slot) (mem e) xp xq xj
  · simp only [Clean,Classical.not_forall,Classical.not_not] at c
    obtain ⟨x,diag⟩ := c
    have hit : x ∈ u := by
      obtain ⟨a,b,rfl,rfl⟩ := shape
      rcases diag with ⟨j,e,_⟩|⟨e,_⟩
      · exact (after_mem e).1
      · exact (after_mem (y := q) e).1
    refine ⟨x,.parallel,f.children _ (fun e => (f.perm base e).mem_iff.mp hit),?_⟩
    intro a b e
    exact ⟨_,_,reduce_diag (f.valid e) (f.form e) ((f.same base e x x).mp diag)⟩

def capacity (n : Nat) := n * ((n+1)^3 * 2)

theorem capacity_next (n : Nat) : (n+2)^3 * 2 + capacity n ≤ capacity (n+1) := by
  unfold capacity
  rw [Nat.succ_mul,Nat.add_comm]
  exact Nat.add_le_add_right
    (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (Nat.le_succ _) _))) _

theorem Family.pool (f : Family n p q P) :
    ∃ pool, pool.length ≤ capacity n ∧ Cover P pool (16*n) := by
  induction n generalizing P with
  | zero =>
    refine ⟨[],Nat.zero_le _,?_⟩
    intro u v e
    have n := f.size e
    obtain ⟨a,b,rfl,rfl⟩ := f.form e
    simp at n
  | succ n ih =>
    by_cases any : ∃ u v, P u v
    · obtain ⟨u,v,base⟩ := any
      obtain ⟨left,le,c⟩ := f.exceptions base
      have small : ∃ r, r.length ≤ capacity n ∧ Cover (ordinary P) r (16*(n+1)) := by
        by_cases live : ∃ a b, ordinary P a b
        · obtain ⟨a,b,e⟩ := live
          obtain ⟨x,m,g,h⟩ := (f.sub (Q := ordinary P) (fun a => a.1)).prepare e (fun a => a.2)
          obtain ⟨pool,l,d⟩ := ih g
          obtain ⟨r,eq,cover⟩ := d.expand h
          exact ⟨r,eq.symm ▸ l,by rwa [Nat.mul_succ,Nat.add_comm]⟩
        · exact ⟨[],Nat.zero_le _,fun {u v} e => False.elim (live ⟨u,v,e⟩)⟩
      obtain ⟨right,lt,d⟩ := small
      refine ⟨left ++ right,?_,?_⟩
      · rw [List.length_append]
        exact Nat.le_trans (Nat.add_le_add le lt) (capacity_next n)
      intro a b e
      by_cases exc : Exceptional a b
      · obtain ⟨r,m,p⟩ := c ⟨e,exc⟩
        exact ⟨r,List.mem_append_left _ m,p.mono (Nat.zero_le _)⟩
      · obtain ⟨r,m,p⟩ := d ⟨e,exc⟩
        exact ⟨r,List.mem_append_right _ m,p⟩
    · exact ⟨[],Nat.zero_le _,fun {u v} e => False.elim (any ⟨u,v,e⟩)⟩

end Qwe.Rauzy.Plain
