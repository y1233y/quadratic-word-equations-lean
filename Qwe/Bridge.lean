import Qwe.Anchors
import Qwe.Recover
import Qwe.Reduction
import Qwe.Growth

/-! From the one-equation shortening problem in §5 to polynomial certificates.
The two constructions enter as parameters here. Qwe.Duality supplies the
matching construction and leaves only the signed shortening requirement. -/
namespace Qwe
namespace Signed

/-- A compressed run can have zero remainder. It then consumes no
piece, even if we reserved one unit in the intermediate estimate. -/
inductive AtMostOne : Sys → Sys → Prop where
  | skip (s : Sys) : AtMostOne s s
  | one {s t : Sys} (p : Piece s t) : AtMostOne s t

theorem AtMostOne.drop (s : Sys) : AtMostOne (([],[])::s) s := .one (.drop _)

/-- A budget of k pieces. The final witness in Lemma 12 records the
exact count after unused units have been discarded by finish. -/
inductive Derivation : Sys → Sys → Nat → Prop where
  | refl (s : Sys) : Derivation s s 0
  | step {s t u : Sys} {k : Nat} (part : AtMostOne s t) (rest : Derivation t u k) :
      Derivation s u (k+1)
  | perm {s t u : Sys} {k : Nat} (order : s.Perm t) (rest : Derivation t u k) :
      Derivation s u k
  | rename {s u : Sys} {k : Nat} (σ : Substitution) (ok : IsRenaming σ)
      (rest : Derivation (replaceSys σ s) u k) : Derivation s u k

theorem Derivation.finish {s t : Sys} {k n : Nat}
    (d : Derivation s t k) (tail : Pieces t n) : ∃ j ≤ k, Pieces s (j+n) := by
  induction d with
  | refl => exact ⟨0,Nat.le_refl _,by simpa using tail⟩
  | step part _ ih =>
    obtain ⟨j,le,witness⟩ := ih tail
    cases part with
    | skip => exact ⟨j,Nat.le_succ_of_le le,witness⟩
    | one p => exact ⟨j+1,Nat.succ_le_succ le,by rw [Nat.succ_add]; exact .step p witness⟩
  | perm order _ ih =>
    obtain ⟨j,le,witness⟩ := ih tail
    exact ⟨j,le,.perm order witness⟩
  | rename σ ok _ ih =>
    obtain ⟨j,le,witness⟩ := ih tail
    exact ⟨j,le,.rename σ ok witness⟩

/-- Local obligation in §5. An equation of minimum current length can
be processed within the given budget, leaving one fewer equation.
The residual system must still be balanced, satisfiable and no larger. -/
def ShortenOne (K p : Nat) : Prop :=
  ∀ s : Sys, s ≠ [] → Balanced s → (∃ h, Solves h s) →
    ∃ (e : Row × Row) (t : Sys) (c : Nat),
      e ∈ s ∧ (∀ a ∈ s, e.1.length + e.2.length ≤ a.1.length + a.2.length) ∧
      Derivation s t c ∧ c ≤ K * (e.1.length + e.2.length + 1)^p ∧
      t.length + 1 = s.length ∧ size t ≤ size s ∧ Balanced t ∧ (∃ g, Solves g t)


/-- A sequence of local reductions has a global schedule with the
original size cap, even though the selected lengths can change. -/
theorem schedule_of_one {K p M : Nat} (one : ShortenOne K p)
    (s : Sys) (cap : size s ≤ M) (bal : Balanced s) (sat : ∃ h, Solves h s) :
    ∃ n, Pieces s n ∧ Schedule M K p s.length n := by
  by_cases empty : s = []
  · subst s
    exact ⟨0,.done,.done⟩
  obtain ⟨e,t,c,_,small,part,cost,drop,sz,good,alive⟩ := one s empty bal sat
  obtain ⟨n,completed,sch⟩ := schedule_of_one one t (Nat.le_trans sz cap) good alive
  have avg := Schedule.minimum cap small
  rw [← drop] at avg ⊢
  obtain ⟨j,le,actual⟩ := part.finish completed
  exact ⟨j+n,actual,.select avg (Nat.le_trans le cost) sch⟩
termination_by s.length
decreasing_by omega

end Signed

theorem balanced_of_one {K p : Nat} (hp : 2 ≤ p) (one : Signed.ShortenOne K p) :
    BalancedBound (2*K) p := by
  intro s bal sat
  obtain ⟨n,steps,sch⟩ := Signed.schedule_of_one one s (Nat.le_refl _) bal sat
  obtain ⟨h,sol,cap⟩ := Signed.short_of_schedule steps sch hp
  exact ⟨h,sol,by omega⟩

theorem main_from_local {K : Nat} (dual : BoundaryReduction)
    (one : Signed.ShortenOne K 13) : ∃ C, CertificateBound C 15 :=
  main_certificate_reduction dual (balanced_of_one (by decide) one)

theorem appendix_from_local {K : Nat} (dual : BoundaryReduction)
    (one : Signed.ShortenOne K 4) : ∃ C, CertificateBound C 6 :=
  appendix_certificate_reduction dual (balanced_of_one (by decide) one)


/-- Graph construction in §4, proved in Qwe.Duality. Preprocessing may change the
system to s'. Its solutions must transfer back without increasing common
length. For every dual solution we ask for local routes, not a global
length inequality for the expanded input. -/
def MatchingConstruction : Prop :=
  ∀ (s : System) (h : Val), sysQuad s → Anchors.Minimum s h →
    (∀ e ∈ s, (∀ a ∈ Anchors.row h e.1, Anchors.Anchored s h a) ∧
               ∀ b ∈ Anchors.row h e.2, Anchors.Anchored s h b) →
    ∃ (s' : System) (t : Signed.Sys),
      (∀ h', sysSolves h' s' → ∃ g, sysSolves g s ∧ common g s ≤ common h' s') ∧
      Signed.Balanced t ∧ Signed.size t ≤ 3 * sysSize s ∧ (∃ z, Signed.Solves z t) ∧
      ∀ z, Signed.Solves z t →
        ∃ (f : Recover.Links) (l : Nat → Nat) (g : Val) (starts : List Nat),
          f.points.length ≤ Signed.H z t + sysSize s ∧ Recover.Routed f l g s' starts

theorem boundary_of_matching (construct : MatchingConstruction) : BoundaryReduction := by
  rintro s q ⟨h,sol⟩
  obtain ⟨m,min⟩ := Anchors.minimum_exists s h sol
  obtain ⟨s',t,undo,bal,sz,sat,localRead⟩ :=
    construct s m q min (fun _ mem => Anchors.every_position min mem)
  refine ⟨t,bal,sz,sat,?_⟩
  intro z hz
  obtain ⟨f,l,g,starts,cap,routed⟩ := localRead z hz
  obtain ⟨valid,len⟩ := Recover.recover routed
  obtain ⟨u,hu,back⟩ := undo g valid
  exact ⟨u,hu,Nat.le_trans back (Nat.le_trans len cap)⟩

theorem certificates_from_constructions {K : Nat} (construct : MatchingConstruction)
    (one : Signed.ShortenOne K 13) : ∃ C, CertificateBound C 15 :=
  main_from_local (boundary_of_matching construct) one

end Qwe
