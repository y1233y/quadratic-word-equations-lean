import Qwe.PositiveTransfer

/-! The entire regular-equation hypothesis reduces to a bound for
standard forms with no diagonal label. Removing and restoring each
diagonal costs at most ten extra runs, independent of the path. -/
namespace Qwe.Rauzy.Plain
variable {x y k p q i j C : Nat} {u v w z a b c d r s t : Row}

theorem cut_form (xp : x ≠ p) (xq : x ≠ q) :
    cut x (p::(a ++ [q])) = p::(cut x a ++ [q]) := by
  simp [cut,Ne.symm xp,Ne.symm xq]

private theorem attach_left (nd : (p::(a ++ [q])).Nodup) (x : Nat) :
    attach x p (p::(a ++ [q])) = x::p::(a ++ [q]) := by
  have e := attach_miss x (List.nodup_cons.mp nd).1
  simpa [attach,put] using e

private theorem attach_right (nd : (q::(b ++ [p])).Nodup) (x : Nat) :
    attach x p (q::(b ++ [p])) = q::(b ++ [x,p]) := by
  rw [←List.cons_append] at nd ⊢
  have miss : p ∉ q::b := fun m =>
    (List.nodup_append.mp nd).2.2 _ m _ List.mem_cons_self rfl
  have e := attach_miss x miss
  unfold attach at e ⊢
  rw [List.flatMap_append,e]
  simp [put]

theorem align_diagonal (d : Diagonal x (p::(a ++ [q])) (q::(b ++ [p])))
    (h : Basic (p::(a ++ [q])) (q::(b ++ [p]))) :
    Walk 5 (p::(a ++ [q])) (q::(b ++ [p]))
      (attach x p (cut x (p::(a ++ [q])))) (attach x p (cut x (q::(b ++ [p])))) := by
  obtain ⟨xp,xq⟩ := d.inner h
  have clean := h.cut x
  rw [cut_form xp xq, cut_form xq xp] at clean ⊢
  rw [attach_left clean.nodup,attach_right clean.flip.nodup]
  refine (to_tails d h).join (j := 1) ?_
  simpa using Walk.bottom q (cut x b ++ [x,p]) (p::cut x a) [x] []

theorem cut_shorter (d : Diagonal x (p::(a ++ [q])) (q::(b ++ [p])))
    (h : Basic (p::(a ++ [q])) (q::(b ++ [p]))) :
    (cut x (p::(a ++ [q]))).length + 1 = (p::(a ++ [q])).length := by
  have mem : x ∈ p::(a ++ [q]) := by
    rcases d with ⟨i,m,_⟩ | ⟨m,_⟩
    · exact (after_mem m).1
    · exact (after_mem (y := q) m).1
  rw [cut,←h.nodup.erase_eq_filter,List.length_erase_of_mem mem]
  simp

def Clean (u v : Row) := ∀ x, ¬Diagonal x u v

theorem Walk.clean (p : Walk k u v w z) (h : Basic u v) (c : Clean u v) : Clean w z := by
  obtain ⟨_,_,s⟩ := p.rev.slides (p.basic h)
  exact fun x d => c x (s.contract (p.basic h) d).1

/-- The remaining hypothesis concerns precisely the jumbled standard
forms. The bound is measured in rotations with the given names fixed. -/
def CoreBound (C : Nat) := ∀ {k u v w z}, Basic u v → StdForm u v → StdForm w z →
  Clean u v → Clean w z → Walk k u v w z → Walk (C * u.length^9) u v w z

theorem core_contract (bound : CoreBound C) (h : Basic u v)
    (first : StdForm u v) (last : StdForm w z) (path : Walk k u v w z) :
    Walk (C * u.length^9 + 10 * u.length) u v w z := by
  generalize eq : u.length = n
  induction n using Nat.strongRecOn generalizing u v w z k with
  | ind n ih =>
    by_cases clean : Clean u v
    · rw [←eq]
      exact (bound h first last clean (path.clean h clean) path).mono (Nat.le_add_right _ _)
    simp only [Clean,Classical.not_forall,Classical.not_not] at clean
    obtain ⟨x,d⟩ := clean
    obtain ⟨p,q,a,b,rfl,rfl⟩ := first
    obtain ⟨r,s,rfl,rfl⟩ := StdForm.align path last
    obtain ⟨j,_,sl⟩ := path.slides h
    obtain ⟨d',proj⟩ := sl.contract h d
    obtain ⟨xp,xq⟩ := d.inner h
    have left := align_diagonal d h
    have right := align_diagonal d' (path.basic h)
    have shorter := cut_shorter d h
    rw [eq] at shorter
    have lt : (cut x (p::(a ++ [q]))).length < n := by omega
    have go := ih _ lt (h.cut x) ⟨p,q,_,_,cut_form xp xq,cut_form xq xp⟩
      ⟨p,q,_,_,cut_form xp xq,cut_form xq xp⟩ proj rfl
    refine ((left.join (go.lift x p)).join right.rev).mono ?_
    have le := Nat.mul_le_mul_left C (Nat.pow_le_pow_left (Nat.le_of_lt lt) 9)
    omega

theorem shorten_from_core (bound : CoreBound C) (h : Basic u v)
    (n : NoSplit u v) (size : 2 ≤ u.length) (path : Walk k u v w z) :
    Walk (C * u.length^9 + 14 * u.length) u v w z := by
  obtain ⟨r,s,std,left⟩ := standardize h n size
  obtain ⟨a,b,fin,right⟩ := standardize (path.basic h) (path.ns h n) (by rwa [←path.perm.1.length_eq])
  have go := core_contract bound (left.basic h) std fin ((left.rev.join path).join right)
  rw [←left.perm.1.length_eq] at go
  refine ((left.join go).join right.rev).mono ?_
  rw [←path.perm.1.length_eq]; omega

end Qwe.Rauzy.Plain
