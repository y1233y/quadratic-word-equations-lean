import Qwe.Checkpoint
import Qwe.PathShorten
import Qwe.Amortized
import Qwe.Potential

/-! The two partial runs and the consecutive complete moves between
them, with a single accounting for all new common prefix sets. -/
namespace Qwe.Signed
variable {e f g : Eqn} {s t : Rauzy.State} {sys : Sys} {C : Nat}

private def Transcribe : Prop := ∀ {e f : Eqn} {s : Rauzy.State} {sys : Sys},
  Chunk e f → Rep e s → Ready f → Balanced (e::sys) →
    ∃ t a, Rauzy.Move s a t ∧ Rep f t

private theorem Legs.read (step : Transcribe) (p : Legs e f) (src : Rep e s)
    (bal : Balanced (e::sys)) :
    ∃ g t as, Rauzy.Path s as t ∧ Rep g t ∧ Chunk g f := by
  induction p generalizing s with
  | last h => exact ⟨_,_,[],.nil _,src,h⟩
  | join h r _ ih =>
    obtain ⟨w,a,act,nxt⟩ := step h src r bal
    obtain ⟨g,t,as,p,q,last⟩ := ih nxt (h.segment.balanced bal)
    exact ⟨g,t,a::as,.cons act p,q,last⟩

private theorem charges {a b p q n m k : Nat} (left : a ≤ p) (right : q ≤ b)
    (size : n ≤ m) (le : k ≤ (a-b+1) * (C * n^12 + 1)) :
    k + 2 ≤ (p-q+1) * (C * (m+1)^12 + 3) := by
  have g := Nat.le_trans le (Nat.mul_le_mul (show a-b+1 ≤ p-q+1 by omega)
    (Nat.add_le_add_right (Nat.mul_le_mul_left C (Nat.pow_le_pow_left
      (show n ≤ m+1 by omega) 12)) 1))
  rw [Nat.mul_succ,Nat.mul_succ]
  omega

private theorem phases (step : Transcribe) (prop : Rauzy.Proposition11 C) : PhaseBound C := by
  intro e f sys seg bal
  refine ⟨seg.potential,?_⟩
  have two : 2 ≤ (potential e - potential f + 1) * (C * (span e+1)^12 + 3) := by
    rw [Nat.succ_mul]; omega
  rcases seg.legs with eq | parts
  · subst f
    exact ⟨0,.refl _,Nat.zero_le _⟩
  cases parts with
  | last h => exact ⟨1,.step (h.piece bal) (.refl _),by omega⟩
  | @join _ mid _ h ready tail =>
    have start := h.segment.balanced bal
    obtain ⟨s,src⟩ := ready.rep start
    obtain ⟨g,t,as,p,dst,last⟩ := tail.read step src start
    have bp : Balanced (Rauzy.unpack s ([],[])::sys) := by rwa [src.unpack]
    obtain ⟨k,d,cap⟩ := p.budget prop src.valid src.distinct bp
    have fin := p.balanced bp
    rw [src.unpack,dst.unpack] at d
    rw [dst.unpack] at fin
    have energy : Rauzy.fuel s ≤ potential e := by rw [Rauzy.fuel,←src.value]; exact h.segment.potential
    have end_le : potential f ≤ Rauzy.fuel t := by rw [Rauzy.fuel,←dst.value]; exact last.segment.potential
    have sz : s.1.length ≤ span e := h.segment.span_eq ▸ src.size
    exact ⟨k+1+1,.step (h.piece bal) (d.trans (.step (last.piece fin) (.refl _))),
      charges energy end_le sz cap⟩

theorem phase_bound (prop : Rauzy.Proposition11 C) : PhaseBound C :=
  phases (fun run src dst bal => run.turn src dst bal) prop

/-- Local estimate for Lemma 12 from Proposition 11. Each complete run is a visible piece.
    Two incomplete runs are allowed per segment. -/
theorem shorten_of_proposition11 (prop : Rauzy.Proposition11 C) :
    ShortenOne (2*(C+4)) 13 :=
  PhaseBound.shorten (phase_bound prop) (fun m h => m.potential h)

/-- Lemma 12, for all equations together. M includes one unit per equation. -/
theorem lemma12 (prop : Rauzy.Proposition11 C) (s : Sys) (bal : Balanced s)
    (sat : ∃ h, Solves h s) :
    ∃ k, Pieces s k ∧ k ≤ 4 * (C+4) * (size s)^13 := by
  obtain ⟨k,p,sch⟩ := schedule_of_one (shorten_of_proposition11 prop) s (Nat.le_refl _) bal sat
  refine ⟨k,p,?_⟩
  have bound := sch.tight_bound (by decide)
  rwa [← Nat.mul_assoc 2 2,show 2*2 = 4 from rfl] at bound

theorem lemma6 (prop : Rauzy.Proposition11 C) (s : Sys) (bal : Balanced s)
    (sat : ∃ h, Solves h s) :
    ∃ h, Solves h s ∧ 1 + H h s ≤ 2 ^ (4 * (C+4) * (size s)^13) := by
  obtain ⟨k,p,lim⟩ := lemma12 prop s bal sat
  obtain ⟨h,sol,le⟩ := restore p
  exact ⟨h,sol,Nat.le_trans le (Nat.pow_le_pow_right (by decide) lim)⟩

end Qwe.Signed
