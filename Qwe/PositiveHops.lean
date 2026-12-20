import Qwe.PositivePool
import Qwe.AssemblyLoops

/-! Standardize each vertex, connect it to one of a polynomial pool
of standard representatives, and delete loops in that pool. -/
namespace Qwe.Rauzy.Plain
variable {x y k p q i j l n : Nat} {u v w z a b c d r s t : Row} {pool : List Pair}

def Linked (u v w z : Row) := ∃ k, Walk k u v w z

theorem Linked.trans (f : Linked u v w z) (g : Linked w z a b) : Linked u v a b := by
  obtain ⟨i,p⟩ := f
  obtain ⟨j,q⟩ := g
  exact ⟨i+j,p.join q⟩

def Standards (u v : Row) : Class := fun w z => Linked u v w z ∧ StdForm w z

theorem standards (h : Basic u v) (n : NoSplit u v) (size : 2 ≤ u.length) :
    ∃ p q, Family u.length p q (Standards u v) := by
  obtain ⟨a,b,⟨p,q,l,r,rfl,rfl⟩,path⟩ := standardize h n size
  refine ⟨p,q,?_,?_,?_,?_,?_⟩
  · rintro w z ⟨⟨_,d⟩,_⟩; exact d.basic h
  · rintro w z ⟨⟨_,d⟩,f⟩; exact StdForm.align (path.rev.join d) f
  · rintro w z ⟨⟨_,d⟩,_⟩; exact d.perm.1.length_eq.symm
  · rintro _ _ _ _ ⟨⟨_,d⟩,_⟩ ⟨⟨_,e⟩,_⟩
    exact d.perm.1.symm.trans e.perm.1
  · rintro _ _ _ _ ⟨⟨_,d⟩,_⟩ ⟨⟨_,e⟩,_⟩ i j
    exact (d.slot h).symm.trans (e.slot h)

theorem near (h : Basic u v) (n : NoSplit u v) (size : 2 ≤ u.length) :
    ∃ pool, pool.length ≤ capacity u.length ∧ Cover (Linked u v) pool (18*u.length) := by
  obtain ⟨_,_,f⟩ := standards h n size
  obtain ⟨pool,le,cover⟩ := f.pool
  refine ⟨pool,le,?_⟩
  rintro w z ⟨_,d⟩
  obtain ⟨a,b,std,t⟩ := standardize (d.basic h) (d.ns h n) (by rwa [←d.perm.1.length_eq])
  obtain ⟨r,m,g⟩ := cover ⟨⟨_,d.join t⟩,std⟩
  exact ⟨r,m,(t.join g).mono (by rw [←d.perm.1.length_eq]; omega)⟩

def Edge (n : Nat) (a b : Pair) := Walk n a.1 a.2 b.1 b.2

theorem hop (cover : Cover (Linked u v) pool n)
    (r : Linked u v a b) (slides : Slides k a b w z) (entry : Walk n c d a b) :
    ∃ l, l ⊆ pool ∧ Assembly.Hops (Edge (n+1+n)) (c,d) l (w,z) := by
  induction slides generalizing c d with
  | nil => exact ⟨[],List.nil_subset _,.done (entry.mono (by omega))⟩
  | @top x a b b' w z k e _ ih =>
    have one := (Slides.top e (Slides.nil (x::a) b')).walk
    have r' := r.trans ⟨1,one⟩
    obtain ⟨next,m,q⟩ := cover r'
    obtain ⟨l,sub,t⟩ := ih r' q.rev
    exact ⟨next::l,List.cons_subset.mpr ⟨m,sub⟩,.via ((entry.join one).join q) t⟩
  | @bottom x a b a' w z k e _ ih =>
    have one := (Slides.bottom e (Slides.nil a' (x::b))).walk
    have r' := r.trans ⟨1,one⟩
    obtain ⟨next,m,q⟩ := cover r'
    obtain ⟨l,sub,t⟩ := ih r' q.rev
    exact ⟨next::l,List.cons_subset.mpr ⟨m,sub⟩,.via ((entry.join one).join q) t⟩

def diameter (n : Nat) := (capacity n + 1) * (18*n+1+18*n)

/-- Polynomial diameter in positive rotations at literally fixed names. -/
theorem shorten (h : Basic u v) (n : NoSplit u v) (size : 2 ≤ u.length)
    (path : Walk k u v w z) : Walk (diameter u.length) u v w z := by
  obtain ⟨pool,l,cover⟩ := near h n size
  obtain ⟨_,_,r⟩ := path.slides h
  obtain ⟨_,sub,t⟩ := hop cover ⟨0,.stay⟩ r .stay
  have short := t.bounded (R := Edge) sub (fun l r => Walk.join l r)
    (fun e a => Walk.mono a e)
  exact Walk.mono short (Nat.mul_le_mul_right _ (Nat.succ_le_succ l))

end Qwe.Rauzy.Plain
