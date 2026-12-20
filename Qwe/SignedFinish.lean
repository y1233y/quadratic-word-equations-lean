import Qwe.SignedCompletion

/-! Select a shortest equation and transfer a uniform bound on elementary
    segments to the local piece budget used in the global schedule. -/
namespace Qwe.Signed

variable {s t : Sys} {h : Assignment} {K p : Nat}

theorem Solves.perm (sol : Solves h s) (p : s.Perm t) : Solves h t :=
  fun e m => sol e (p.mem_iff.mpr m)

theorem size_perm (p : s.Perm t) : size s = size t := by
  induction p with
  | nil => rfl
  | cons _ _ ih => rw [size_cons,size_cons,ih]
  | swap => simp only [size_cons]; omega
  | trans _ _ ih jh => exact ih.trans jh

theorem side_perm (p : s.Perm t) (x : Nat) : L x s = L x t ∧ R x s = R x t := by
  induction p with
  | nil => exact ⟨rfl,rfl⟩
  | cons _ _ ih => simp [ih]
  | swap => simp only [L_cons,R_cons]; omega
  | trans _ _ ih jh => exact ⟨ih.1.trans jh.1,ih.2.trans jh.2⟩

theorem Balanced.perm (bal : Balanced s) (p : s.Perm t) : Balanced t := by
  apply balanced_of_bounds
  intro x
  obtain ⟨l,r⟩ := side_perm p x
  rw [← l,← r]
  exact bal.bounds x

theorem shortest (s : Sys) (nonempty : s ≠ []) :
    ∃ e t, s.Perm (e::t) ∧ ∀ a ∈ s, span e ≤ span a := by
  induction s with
  | nil => contradiction
  | cons e s ih =>
    by_cases empty : s = []
    · subst s
      exact ⟨e,[],.rfl,by simp⟩
    obtain ⟨f,t,per,lo⟩ := ih empty
    by_cases le : span e ≤ span f
    · refine ⟨e,s,.rfl,?_⟩
      intro a m
      rcases List.mem_cons.mp m with rfl | m
      · exact Nat.le_refl _
      · exact Nat.le_trans le (lo _ m)
    · refine ⟨f,e::t,(per.cons e).trans (List.Perm.swap ..),?_⟩
      intro a m
      rcases List.mem_cons.mp m with rfl | m
      · omega
      · exact lo _ m

/-- Without any shortening hypothesis, a satisfiable balanced signed
    system admits a finite derivation all the way to the empty system. -/
theorem terminate (s : Sys) (bal : Balanced s) (sat : ∃ h, Solves h s) :
    ∃ k, Pieces s k := by
  cases s with
  | nil => exact ⟨0,.done⟩
  | cons e s =>
    obtain ⟨h,sol⟩ := sat
    obtain ⟨t,c,rest⟩ := finish_selected e s h bal sol
    obtain ⟨len,_,bt⟩ := c.control bal
    obtain ⟨a,d⟩ := c.derive bal
    obtain ⟨b,tail⟩ := terminate t bt rest
    obtain ⟨j,_,path⟩ := d.finish tail
    exact ⟨j+b,path⟩
termination_by s.length
decreasing_by subst_vars; simp [len]

theorem ShortenSegments.shortenOne (short : ShortenSegments K p) :
    ShortenOne (K+1) (p+1) := by
  rintro s nonempty bal ⟨h,sol⟩
  obtain ⟨e,v,per,min⟩ := shortest s nonempty
  have bv := bal.perm per
  obtain ⟨t,c,sat⟩ := finish_selected e v h bv (sol.perm per)
  obtain ⟨k,d,cap⟩ := c.shorten short bv
  obtain ⟨len,sz,good⟩ := c.control bv
  refine ⟨e,t,k,per.mem_iff.mpr List.mem_cons_self,min,.perm per d,cap,?_,?_,good,sat⟩
  · rw [len,per.length_eq,List.length_cons]
  · rwa [size_perm per]

theorem ShortenSegments.bound (short : ShortenSegments K p) (hp : 1 ≤ p) :
    BalancedBound (2*(K+1)) (p+1) :=
  balanced_of_one (by omega) short.shortenOne

end Qwe.Signed
