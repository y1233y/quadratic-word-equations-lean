import Qwe.PositiveHops

/-! Appendix B.8. Every name is the immutable black finishing
endpoint. A rotation costs one run and its inverse is a rotation.
The hypothesis TwoRepresentatives isolates the remaining part of
the proposition in B.3 for large contracted pairs. -/
namespace Qwe.Rauzy.Plain
variable {u v w z a b c d : Row} {k n C : Nat} {r s : Pair}

/-- Standard forms displaying the six-name pattern. -/
def HasSix (u v : Row) := ∃ x y a b, u = x::(a ++ [y]) ∧
    v = y::(b ++ [x]) ∧ Pattern.Six a b

def NearOne (n : Nat) (u v : Row) (r s : Pair) :=
  Walk n u v r.1 r.2 ∨ Walk n u v s.1 s.2

/-- This is a hypothesis, restricted to the case actually needed in
the proof of Lemma 41. The component has fixed labels and slots.
The size condition excludes the bounded case of at most ten names. -/
def TwoRepresentatives (C : Nat) : Prop :=
  ∀ {u v : Row}, Basic u v → StdForm u v → Clean u v → 10 < u.length →
    ∃ r s : Pair, ∀ {a b}, Linked u v a b → HasSix a b → NearOne (C*u.length) a b r s

namespace Linear

private theorem regular (h : Basic u v) (std : StdForm u v) : NoSplit u v := by
  obtain ⟨x,y,a,b,rfl,rfl⟩ := std
  intro l r c d hl hr perm nz
  have hx : x ∈ l := by
    obtain ⟨i,t,rfl⟩ := List.exists_cons_of_ne_nil nz
    exact List.mem_cons.mpr (.inl (List.cons.inj hl).1)
  have endpt : d = [] := by
    by_cases e : d = []
    · exact e
    have last := congrArg List.getLast? hr
    rw [←List.cons_append,List.getLast?_append,List.getLast?_singleton,
      List.getLast?_append,List.getLast?_eq_some_getLast e] at last
    have hit : x ∈ d := List.mem_of_getLast? (show d.getLast? = some x by
      rw [List.getLast?_eq_some_getLast e]; exact last.symm)
    exact False.elim ((List.nodup_append.mp (hr ▸ h.flip.nodup)).2.2 x
      (perm.mem_iff.mp hx) _ hit rfl)
  have len := h.perm.length_eq
  rw [hl,hr,endpt,List.append_nil,List.length_append,perm.length_eq] at len
  exact List.length_eq_zero_iff.mp (by omega)

private theorem pattern (h : Basic u v) (std : StdForm u v)
    (clean : Clean u v) (ne : ¬Exceptional u v) : HasSix u v := by
  obtain ⟨x,y,a,b,rfl,rfl⟩ := std
  exact ⟨x,y,a,b,rfl,rfl,Classical.byContradiction fun no =>
    ne (Pattern.Core.shape ⟨h,clean,no⟩)⟩

/-- As long as we may choose r, choose it. At the first edge
where it is unavailable, the target has a return to s. -/
private theorem first_change
    (pool : ∀ {a b}, Linked u v a b → NearOne n a b r s)
    (linked : Linked u v a b) (path : Slides k a b w z)
    (first : Walk n a b r.1 r.2) (last : ¬ Walk n w z r.1 r.2) :
    Walk (n+1+n) r.1 r.2 s.1 s.2 := by
  induction path with
  | nil => exact False.elim (last first)
  | @top x a b b' w z k move _ ih =>
    have one := (Slides.top move (Slides.nil (x::a) b')).walk
    have link := linked.trans ⟨1,one⟩
    by_cases ok : Walk n (x::a) b' r.1 r.2
    · exact ih link ok last
    exact (first.rev.join one).join ((pool link).resolve_left ok)
  | @bottom x a b a' w z k move _ ih =>
    have one := (Slides.bottom move (Slides.nil a' (x::b))).walk
    have link := linked.trans ⟨1,one⟩
    by_cases ok : Walk n a' (x::b) r.1 r.2
    · exact ih link ok last
    exact (first.rev.join one).join ((pool link).resolve_left ok)

private theorem via (pool : ∀ {a b}, Linked u v a b → NearOne n a b r s)
    (path : Slides k u v w z) (first : Walk n u v r.1 r.2) :
    Walk (4*n+1) u v w z := by
  by_cases same : Walk n w z r.1 r.2
  · exact (first.join same.rev).mono (by omega)
  have bridge := first_change pool (show Linked u v u v from ⟨0,.stay⟩) path first same
  have last := (pool ⟨_,path.walk⟩).resolve_left same
  exact ((first.join bridge).join last.rev).mono (by omega)

theorem bridge (pool : ∀ {a b}, Linked u v a b → NearOne n a b r s)
    (path : Slides k u v w z) : Walk (4*n+1) u v w z := by
  rcases pool (show Linked u v u v from ⟨0,.stay⟩) with l|g
  · exact via pool path l
  exact via (r := s) (s := r) (fun e => (pool e).symm) path g

private theorem uniform (two : TwoRepresentatives C) (h : Basic u v)
    (std : StdForm u v) (clean : Clean u v) (big : 10 < u.length)
    (ordinary : ∀ {a b}, Standards u v a b → ¬Exceptional a b) :
    ∃ r s, ∀ {a b}, Linked u v a b → NearOne ((2+C)*u.length) a b r s := by
  obtain ⟨r,s,reach⟩ := two h std clean big
  refine ⟨r,s,?_⟩
  rintro a b ⟨i,d⟩
  obtain ⟨c,e,f,p⟩ := standardize (d.basic h) (d.ns h (regular h std))
    (by rw [←d.perm.1.length_eq]; omega)
  have q := d.join p
  have linked : Linked u v c e := ⟨_,q⟩
  have six := pattern (q.basic h) f (q.clean h clean) (ordinary ⟨linked,f⟩)
  rw [←d.perm.1.length_eq] at p
  rw [Nat.add_mul]
  exact (reach linked six).imp (fun x => p.join x) (fun x => p.join x)

private theorem bounded (small : u.length ≤ 10) (pos : 2 ≤ u.length) :
    diameter u.length ≤ 999999980 * u.length := by
  have c : capacity u.length ≤ 10*(11^3*2) := Nat.mul_le_mul small
    (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega) 3))
  unfold diameter
  exact Nat.le_trans (Nat.mul_le_mul_right _ (Nat.succ_le_succ c)) (by omega)

/-- The contracted bound. In the exceptional component all standard
forms are reached from an exceptional one by at most four rotations.
Otherwise use the two representatives and the first crossing edge. -/
theorem contracted (two : TwoRepresentatives C) (h : Basic u v)
    (std : StdForm u v) (last : StdForm w z) (clean : Clean u v)
    (path : Walk k u v w z) :
    Walk ((4*C+999999980)*u.length) u v w z := by
  have size : 2 ≤ u.length := by obtain ⟨_,_,_,_,rfl,_⟩ := std; simp
  by_cases big : 10 < u.length
  case neg =>
    exact (shorten h (regular h std) size path).mono
      (Nat.le_trans (bounded (by omega) size) (Nat.mul_le_mul_right _ (by omega)))
  by_cases exc : ∃ a b, Standards u v a b ∧ Exceptional a b
  · obtain ⟨a,b,⟨⟨_,go⟩,_⟩,special⟩ := exc
    have l := (special.return (go.basic h) go.rev std).2
    have r := (special.return (go.basic h) (go.rev.join path) last).2
    exact (l.rev.join r).mono (by rw [Nat.add_mul]; omega)
  obtain ⟨_,_,pool⟩ := uniform two h std clean big (fun m e => exc ⟨_,_,m,e⟩)
  obtain ⟨_,_,slides⟩ := path.slides h
  exact (bridge pool slides).mono (by rw [Nat.add_mul,Nat.add_mul,Nat.mul_assoc]; omega)

end Linear
end Qwe.Rauzy.Plain
