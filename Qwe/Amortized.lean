import Qwe.SignedFinish
import Qwe.PartialRun

/-! Amortization in Lemma 12. Common prefix cuts are counted directly,
without constructing the graph of inversions. -/
namespace Qwe.Signed
variable {e f : Eqn} {sys s t : Sys} {C m : Nat}

def PhaseBound (C : Nat) : Prop :=
  ∀ {e f : Eqn} {s : Sys}, Segment e f → Balanced (e::s) →
    potential f ≤ potential e ∧
    ∃ k, Derivation (e::s) (f::s) k ∧
      k ≤ (potential e - potential f + 1) * (C * (span e+1)^12 + 3)

private theorem pay {p q a b u v k l : Nat}
    (d : q ≤ p) (dec : a < b) (mono : u ≤ q)
    (h : k ≤ (p-q+1) * (v + 3)) (tail : l ≤ (u+a+1) * (v+4)) :
    k + (l+1) ≤ (p+b+1) * (v+4) := by
  have one : k+1 ≤ (p-q+1) * (v+4) := by
    rw [Nat.mul_succ]
    omega
  have need := Nat.add_le_add one tail
  rw [← Nat.add_mul] at need
  have := Nat.le_trans need (Nat.mul_le_mul_right (v+4)
    (show p-q+1+(u+a+1) ≤ p+b+1 by omega))
  omega

def Decrease : Prop :=
  ∀ {e f : Eqn} {s t : Sys}, Move e s f t → Balanced (e::s) → potential f ≤ potential e

theorem Completion.amortized {e : Eqn} {s t : Sys} (seg : PhaseBound C) (dec : Decrease)
    (c : Completion e s t) (bal : Balanced (e::s)) (m : Nat) (cap : span e ≤ m) :
    ∃ k, Derivation (e::s) t k ∧
      k ≤ (potential e + span e + 1) * (C * (m+1)^12 + 4) := by
  obtain ⟨f,part,last⟩ := c.factor bal
  obtain ⟨p,k,d,lim⟩ := seg part bal
  have kcap : k ≤ (potential e - potential f + 1) * (C * (m+1)^12 + 3) := Nat.le_trans lim (Nat.mul_le_mul_left _ (Nat.add_le_add_right
    (Nat.mul_le_mul_left C (Nat.pow_le_pow_left (Nat.succ_le_succ cap) 12)) 3))
  rcases last with ⟨rfl,rfl⟩ | ⟨a,v,mv,small,tail⟩
  · refine ⟨k+1,d.trans (.step (.drop _) (.refl _)),?_⟩
    have := Nat.le_trans kcap (Nat.mul_le_mul_right _
      (show potential e - potential ([],[]) + 1 ≤ potential e + span e + 1 by omega))
    rw [Nat.mul_succ]
    omega
  · have head := part.balanced bal
    have lt : span a < span e := by rwa [part.span_eq] at small
    obtain ⟨b,db,hb⟩ := tail.amortized seg dec (mv.balanced head) m (by omega)
    exact ⟨_,d.trans (.step (mv.piece head) db),pay p lt (dec mv head) kcap hb⟩
termination_by span e
decreasing_by exact lt

theorem Completion.len13 (seg : PhaseBound C) (dec : Decrease)
    (c : Completion e s t) (bal : Balanced (e::s)) :
    ∃ k, Derivation (e::s) t k ∧ k ≤ (2*(C+4)) * (span e+1)^13 := by
  obtain ⟨k,d,le⟩ := c.amortized seg dec bal _ (Nat.le_refl _)
  refine ⟨k,d,Nat.le_trans le ?_⟩
  have h := potential_span e
  have hi : 0 < (span e + 1)^12 := Nat.pow_pos (by omega)
  rw [Nat.pow_succ (span e+1) 12,Nat.mul_comm ((span e+1)^12) (span e+1),
    Nat.mul_mul_mul_comm 2 (C+4) (span e+1) _, Nat.add_mul (C) 4]
  exact Nat.mul_le_mul (by omega) (by omega)

theorem PhaseBound.shorten (seg : PhaseBound C) (dec : Decrease) :
    ShortenOne (2*(C+4)) 13 := by
  rintro s nonempty bal ⟨h,sol⟩
  obtain ⟨e,v,per,min⟩ := shortest s nonempty
  have bv := bal.perm per
  obtain ⟨t,c,sat⟩ := finish_selected e v h bv (sol.perm per)
  obtain ⟨k,d,cap⟩ := c.len13 seg dec bv
  obtain ⟨len,sz,good⟩ := c.control bv
  refine ⟨e,t,k,per.mem_iff.mpr List.mem_cons_self,min,.perm per d,cap,?_,?_,good,sat⟩
  · rw [len,per.length_eq,List.length_cons]
  · rwa [size_perm per]

end Qwe.Signed
