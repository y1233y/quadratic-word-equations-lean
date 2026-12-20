import Qwe.Duality

/-! Restrict both alphabets explicitly. The auxiliary alphabet consists
of the names occurring as constants in the signed system, with both signs.
Erasing unused names commutes with reversal and sign change. -/
namespace Qwe
namespace Signed

def namesIn : Token → Option Nat
  | (.con a,_) => some a
  | (.var _,_) => none

def alphabet (t : Sys) : List Nat :=
  ((t.flatMap (fun e => e.1 ++ e.2)).filterMap namesIn).eraseDups

def select (A : List Nat) (w : List Letter) :=
  w.filter (fun a => decide (a.1 ∈ A))

def projectSol (A : List Nat) (g : Assignment) : Assignment :=
  fun x => select A (g x)

theorem select_bar (A : List Nat) (v : List Letter) :
    select A (bar v) = bar (select A v) := by
  induction v with
  | nil => rfl
  | cons a v ih =>
    change select A (bar ([a] ++ v)) = bar (select A (a::v))
    rw [bar_append]
    unfold select at ih ⊢
    rw [List.filter_append,ih]
    by_cases m : a.1 ∈ A
    · simp [bar,m]
    · simp [bar,m]

theorem select_expand (g : Assignment) (A : List Nat) (u : Row)
    (ok : ∀ c ∈ u, ∀ a, namesIn c = some a → a ∈ A) :
    expand (projectSol A g) u = select A (expand g u) := by
  induction u with
  | nil => rfl
  | cons c u ih =>
    have h := ih fun b mb => ok b (List.mem_cons_of_mem _ mb)
    rw [expand_cons,expand_cons,h]
    suffices read (projectSol A g) c = select A (read g c) by
      rw [this]; simp [select]
    rcases c with ⟨c,d⟩
    cases c with
    | con a =>
      have live : a ∈ A := ok _ (List.mem_cons_self ..) _ rfl
      cases d <;> simp [read,select,bar,live]
    | var x =>
      cases d
      · rfl
      · exact (select_bar A (g x)).symm

theorem over_own_alphabet {t : Sys} {g : Assignment} (sol : Solves g t) :
    Solves (projectSol (alphabet t) g) t ∧
    ∀ x c, c ∈ projectSol (alphabet t) g x → c.1 ∈ alphabet t := by
  constructor
  · intro e m
    have ok (c) (hc : c ∈ e.1 ++ e.2) (a) (h : namesIn c = some a) : a ∈ alphabet t := by
      rw [alphabet,List.mem_eraseDups]
      exact List.mem_filterMap.mpr ⟨c,List.mem_flatMap.mpr ⟨e,m,hc⟩,h⟩
    rw [select_expand g _ e.1 (fun c mc => ok c (List.mem_append_left _ mc)),
      select_expand g _ e.2 (fun c mc => ok c (List.mem_append_right _ mc)),sol e m]
  · intro x c h
    exact of_decide_eq_true (List.mem_filter.mp h).2
end Signed

theorem common_restrict (A : List Nat) (s : System) (h : Val)
    (ha : ∀ e ∈ s, AlphabetOn A e) (sol : sysSolves h s) :
    sysSolves (restrictVal A h) s ∧ common (restrictVal A h) s ≤ common h s := by
  refine ⟨fun e m => (alphabet_restriction (ha e m) (sol e m)).1,?_⟩
  induction s with
  | nil => exact Nat.le_refl _
  | cons e s ih =>
    have p := (alphabet_restriction (ha e (by simp)) (sol e (by simp))).2.2.2
    exact Nat.add_le_add p (ih (fun a m => ha a (List.mem_cons_of_mem _ m))
      (fun a m => sol a (List.mem_cons_of_mem _ m)))

/-- Lemma 5 for a supplied finite alphabet. The constructed system
has a solution using its own finite signed alphabet. The recovery
works even for signed solutions containing additional letters. -/
theorem lemma5_finite (A : List Nat) (s : System) (ha : ∀ e ∈ s, AlphabetOn A e)
    (q : sysQuad s) (sat : ∃ h, sysSolves h s ∧ ∀ x c, c ∈ h x → c ∈ A) :
    ∃ t : Signed.Sys, Signed.Balanced t ∧ Signed.size t ≤ 3 * sysSize s ∧
      (∃ g, Signed.Solves g t ∧ ∀ x c, c ∈ g x → c.1 ∈ Signed.alphabet t) ∧
      ∀ g, Signed.Solves g t →
        ∃ h, sysSolves h s ∧ (∀ x c, c ∈ h x → c ∈ A) ∧
          common h s ≤ Signed.H g t + sysSize s := by
  obtain ⟨u,hu,_⟩ := sat
  obtain ⟨t,bal,sz,⟨g,hg⟩,back⟩ := lemma5 s q ⟨u,hu⟩
  refine ⟨t,bal,sz,⟨_,Signed.over_own_alphabet hg⟩,?_⟩
  intro z hz
  obtain ⟨h,sol,bound⟩ := back z hz
  obtain ⟨good,le⟩ := common_restrict A s h ha sol
  exact ⟨_,good,fun _ _ hc => of_decide_eq_true (List.mem_filter.mp hc).2,Nat.le_trans le bound⟩

end Qwe
