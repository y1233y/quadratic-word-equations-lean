import Qwe.SignedProgress

/-!
# Finishing a selected equation and splitting its path into segments

The terminating path is unconditional. The quantitative conclusion takes
only endpoint shortening of genuine single-symbol transfer paths as a
hypothesis. A unit is charged for the final deletion of the empty equation.
-/
namespace Qwe.Signed

inductive Completion : (Row × Row) → Sys → Sys → Prop where
  | done (s : Sys) : Completion ([],[]) s s
  | step {e f : Row × Row} {s t u : Sys} (m : Move e s f t)
      (rest : Completion f t u) : Completion e s u

variable {e f : Row × Row} {s t u : Sys} {h : Assignment}

/-- Termination by the lexicographic measure (H, size) of §5.1. -/
theorem finish_selected (e : Row × Row) (s : Sys) (h : Assignment)
    (bal : Balanced (e::s)) (sol : Solves h (e::s)) :
    ∃ t, Completion e s t ∧ ∃ k, Solves k t := by
  by_cases he : e = ([],[])
  · subst e
    exact ⟨s,.done s,h,(solves_cons.mp sol).2⟩
  obtain ⟨f,v,g,m,hg,dec⟩ := progress bal sol he
  obtain ⟨t,r,sat⟩ := finish_selected f v g (m.balanced bal) hg
  exact ⟨t,.step m r,sat⟩
termination_by (H h (e::s),size (e::s))
decreasing_by
  rcases dec with lt | ⟨eq,lt⟩
  · exact Prod.Lex.left _ _ lt
  · rw [eq]
    exact Prod.Lex.right _ lt

theorem Completion.control (c : Completion e s t) (bal : Balanced (e::s)) :
    t.length = s.length ∧ size t ≤ size (e::s) ∧ Balanced t := by
  induction c with
  | done s =>
    refine ⟨rfl,by rw [size_cons]; omega,?_⟩
    apply balanced_of_bounds
    intro x
    simpa using bal.bounds x
  | step m _ ih =>
    obtain ⟨len,cap⟩ := m.sizes bal
    obtain ⟨len',cap',bt⟩ := ih (m.balanced bal)
    exact ⟨len'.trans len,Nat.le_trans cap' cap,bt⟩

theorem Completion.derive (c : Completion e s t) (bal : Balanced (e::s)) :
    ∃ k, Derivation (e::s) t k := by
  induction c with
  | done s => exact ⟨1,.step (.drop s) (.refl _)⟩
  | step m _ ih =>
    obtain ⟨k,d⟩ := ih (m.balanced bal)
    exact ⟨_,.step (m.piece bal) d⟩

/-- Maximal initial fixed-size part, followed by a strict decrease or the
    removal of the empty equation. No restrictions on the starting heads. -/
theorem Completion.factor (c : Completion e s t) (bal : Balanced (e::s)) :
    ∃ f, Segment e f ∧ ((f = ([],[]) ∧ t = s) ∨
      ∃ a v, Move f s a v ∧ span a < span f ∧ Completion a v t) := by
  induction c with
  | done s => exact ⟨_,.refl _,.inl ⟨rfl,rfl⟩⟩
  | step m tail ih =>
    rcases m.shape bal with short | ⟨same,tr⟩
    · exact ⟨_,.refl _,.inr ⟨_,_,m,short,tail⟩⟩
    · subst_vars
      obtain ⟨f,seg,rest⟩ := ih (m.balanced bal)
      exact ⟨f,.cons tr seg,rest⟩

theorem Derivation.trans {a b : Nat} (d : Derivation s t a) (r : Derivation t u b) :
    Derivation s u (a+b) := by
  induction d with
  | refl => simpa using r
  | step part _ ih => rw [Nat.succ_add]; exact .step part (ih r)
  | perm p _ ih => exact .perm p (ih r)
  | rename σ ok _ ih => exact .rename σ ok (ih r)

variable {K p : Nat}

/-- Linear number of size decreases, including the last deletion. Each
    decrease pays for at most one preceding size-preserving segment. -/
theorem Completion.budget {e : Row × Row} {s t : Sys} (short : ShortenSegments K p) (c : Completion e s t)
    (bal : Balanced (e::s)) (m : Nat) (cap : span e ≤ m) :
    ∃ k, Derivation (e::s) t k ∧ k ≤ (span e + 1) * (K * (m+1)^p + 1) := by
  obtain ⟨f,seg,last⟩ := c.factor bal
  obtain ⟨a,da,ha⟩ := short e f s bal seg
  have bound : a ≤ K * (m+1)^p := Nat.le_trans ha
    (Nat.mul_le_mul_left K (Nat.pow_le_pow_left (Nat.succ_le_succ cap) p))
  rcases last with ⟨rfl,rfl⟩ | ⟨q,v,mv,le,tail⟩
  · refine ⟨a+1,da.trans (.step (.drop _) (.refl _)),?_⟩
    rw [Nat.succ_mul]
    omega
  · have head := seg.balanced bal
    have smaller : span q < span e := by rw [seg.span_eq] at le; exact le
    obtain ⟨b,db,hb⟩ := tail.budget short (mv.balanced head) m (by omega)
    have paid := Nat.le_trans hb
      (Nat.mul_le_mul_right (K * (m+1)^p + 1) (show span q + 1 ≤ span e from smaller))
    refine ⟨_,da.trans (.step (mv.piece head) db),?_⟩
    rw [Nat.succ_mul]
    omega
termination_by span e
decreasing_by exact smaller

theorem Completion.shorten (short : ShortenSegments K p) (c : Completion e s t)
    (bal : Balanced (e::s)) :
    ∃ k, Derivation (e::s) t k ∧ k ≤ (K+1) * (span e + 1)^(p+1) := by
  obtain ⟨k,d,cap⟩ := c.budget short bal _ (Nat.le_refl _)
  refine ⟨k,d,Nat.le_trans cap ?_⟩
  rw [Nat.pow_succ,← Nat.mul_assoc,Nat.mul_comm (span e + 1)]
  apply Nat.mul_le_mul_right
  rw [Nat.succ_mul]
  have pos : 0 < (span e+1)^p := Nat.pow_pos (by omega)
  omega

end Qwe.Signed
