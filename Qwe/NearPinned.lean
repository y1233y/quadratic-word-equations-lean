import Qwe.NearCanonical

/-! A renaming between two normal forms with Z must fix the first
two names and their signs. Pulling a placement along that renaming
preserves the common start and the other free point. -/
namespace Qwe.Rauzy.Near
open Diagram
variable {F : Frame} {m : Place} {s t : State} {u v : Row}

private theorem take (m : Place) (f : Nat → Nat) (d : Nat → Bool) (z : Point) (u : Row) :
    initial (pull m f d) z u = initial m z (u.map (paint f d)) := by
  cases u <;> rfl

private theorem edges (m : Place) (f : Nat → Nat) (d : Nat → Bool) (z : Point) (u : Row) :
    gaps (pull m f d) z u = gaps m z (u.map (paint f d)) := by
  induction u with
  | nil => rfl
  | cons x u ih =>
    rw [List.map_cons,gaps,gaps,take,ih]
    have eq : exit (pull m f d) x = exit m (paint f d x) := by
      unfold exit paint pull
      cases x.sign <;> cases d x.name <;> simp
    rw [eq]; rfl

theorem equivalent_pinned (h : blank s = normal true u) (k : blank t = normal true v)
    (e : Equivalent s t) (d : Displays F m s) :
    ∃ n, Displays F n t ∧ (∀ b, pin n b = pin m b) := by
  obtain ⟨f,c,_,_,rfl⟩ := e.symm
  have a : rename f c (blank t) = normal true u := by
    have eq : rename f c (blank t) = blank (rename f c t) := by
      simp only [rename,blank,List.map_map]; rfl
    exact eq.trans h
  rw [k] at a
  have first := congrArg Prod.fst a
  simp only [normal,rename,ite_true,List.cons_append,List.nil_append,
    List.map_cons,List.cons.injEq] at first
  have same : f 0 = 0 ∧ c 0 = false ∧ f 1 = 1 ∧ c 1 = false := by
    have x : paint f c A = A := first.1
    have y : paint f c Z = Z := first.2.1
    simp [paint,A,Z] at x y
    exact ⟨x.1,x.2,y⟩
  refine ⟨pull m f c,⟨(take ..).trans (d.meet.trans (take ..).symm),
    by rw [edges]; exact d.top,by rw [edges]; exact d.bottom⟩,?_⟩
  intro b
  rcases same with ⟨a,e,g,h⟩
  cases b <;> simp [pin,pull,a,e,g,h]

theorem canonical_pinned (p : Proper s) (h : blank s = normal true u)
    (pos : ∀ x ∈ u, x.sign = false) (d : Displays F m s) :
    ∃ w n, Equivalent s w ∧ blank w = normal true (canonical u.length) ∧
      Displays F n w ∧ (∀ b, pin n b = pin m b) := by
  obtain ⟨w,e,b⟩ := canonical_normal p h pos
  obtain ⟨n,a,k⟩ := equivalent_pinned h b e d
  exact ⟨w,n,e,b,a,k⟩

end Qwe.Rauzy.Near
