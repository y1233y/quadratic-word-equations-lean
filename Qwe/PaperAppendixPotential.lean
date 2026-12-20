import Qwe.PaperPotentialBounds
import Qwe.PaperAppendixAssembly

/-!
Appendix B, §5.4. Apply the cubic run bound to the first fixed
component. Charge changes of component to the inversion potential,
then sum the fourth powers over the successive shortest equations.
-/
namespace Qwe.Rauzy

variable {s t u : State} {as : List Act} {a : Act}
  {m : Signed.Eqn} {sys : Signed.Sys} {k n C : Nat}

theorem restricted_cubic (prop : Appendix.Cubic C) (v : Valid s) (d : Distinct s)
    (hk : 0 < k) (cm : Signed.Common (names s.1) (names s.2) k)
    (p : Path (front s k) as (front t k)) (i : Irred (front t k))
    (restEq : rest s k m = rest t k m) (bal : Signed.Balanced (unpack s m :: sys)) :
    ∃ l, Signed.Derivation (unpack s m :: sys) (unpack t m :: sys) l ∧ l ≤ C * s.1.length^3 := by
  have vf := front_valid v cm
  have c := prop vf (front_distinct d hk) i p
  rw [←front_unpack s k m] at bal
  obtain ⟨l,der,cap⟩ := c.derive vf p.order.1 bal
  rw [front_unpack,restEq,front_unpack] at der
  exact ⟨l,der,Nat.le_trans cap (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
      (by simp [front,Nat.min_le_right]) 3))⟩

theorem SameFirst.cubic_budget (h : SameFirst s t) (prop : Appendix.Cubic C) (p : Path s as t)
    (v : Valid s) (d : Distinct s) (bal : Signed.Balanced (unpack s m :: sys)) :
    ∃ l, Signed.Derivation (unpack s m :: sys) (unpack t m :: sys) l ∧ l ≤ C * s.1.length^3 := by
  obtain ⟨k,hk,cap,cm,min⟩ := first_component v d
  obtain ⟨bs,r,eq1,eq2⟩ := p.restrict v d hk cap cm
  have i : Irred (front t k) := front_irred (by
    intro j hj lt c
    obtain ⟨i,hi,le,old⟩ := h j hj (by omega) c
    exact min i hi (by omega) old)
  exact restricted_cubic prop v d hk cm r i (by simp [rest,eq1,eq2]) bal

theorem Path.cubic_path {s t : State} {as : List Act} (p : Path s as t) (prop : Appendix.Cubic C)
    (v : Valid s) (d : Distinct s) (bal : Signed.Balanced (unpack s m :: sys)) :
    ∃ l, Signed.Derivation (unpack s m :: sys) (unpack t m :: sys) l ∧
      l ≤ (fuel s - fuel t + 1) * (C * s.1.length^3 + 1) := by
  rcases p.splitFirst v with st | ⟨u,w,bs,cs,b,_,before,step,after,st,k,_,cap,lost,gain⟩
  · obtain ⟨l,der,le⟩ := st.cubic_budget prop p v d bal
    refine ⟨l,der,?_⟩
    rw [Nat.succ_mul]
    omega
  · have vu := before.valid v
    have vw := step.valid vu
    have xu := before.balanced bal
    have cut := step.paper_lt vu cap lost gain
    have decr := before.paper_le v
    have lt : fuel w < fuel s := by omega
    have end_le := after.paper_le vw
    obtain ⟨l,der,le⟩ := st.cubic_budget prop before v d bal
    obtain ⟨j,last,bound⟩ := after.cubic_path prop vw step.distinct ((step.block m).balanced xu)
    have same := (before.append (.cons step (.nil _))).length
    rw [←same] at bound
    refine ⟨_,der.trans (.step ((step.block m).piece xu) last),?_⟩
    have more := Nat.mul_le_mul_right (C * s.1.length^3 + 1)
      (show fuel w - fuel t + 1 + 1 ≤ fuel s - fuel t + 1 by omega)
    rw [Nat.succ_mul] at more
    omega
termination_by fuel s
decreasing_by exact lt
end Qwe.Rauzy

namespace Qwe.Signed
variable {e f g : Eqn} {s t : Rauzy.State} {sys : Sys} {C : Nat}

def CubicPhase (C : Nat) : Prop :=
  ∀ {e f : Eqn} {s : Sys}, Segment e f → Balanced (e::s) →
    potential f ≤ potential e ∧
    ∃ k, Derivation (e::s) (f::s) k ∧
      k ≤ (potential e - potential f + 1) * (C * (span e+1)^3 + 3)

private theorem pay_cubic {p q a b u v k l : Nat}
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

theorem Completion.cubic_amortized {e : Eqn} {s t : Sys} (seg : CubicPhase C) (dec : Decrease)
    (c : Completion e s t) (bal : Balanced (e::s)) (m : Nat) (cap : span e ≤ m) :
    ∃ k, Derivation (e::s) t k ∧
      k ≤ (potential e + span e + 1) * (C * (m+1)^3 + 4) := by
  obtain ⟨f,part,last⟩ := c.factor bal
  obtain ⟨p,k,d,lim⟩ := seg part bal
  have kcap : k ≤ (potential e - potential f + 1) * (C * (m+1)^3 + 3) := Nat.le_trans lim (Nat.mul_le_mul_left _ (Nat.add_le_add_right
    (Nat.mul_le_mul_left C (Nat.pow_le_pow_left (Nat.succ_le_succ cap) 3)) 3))
  rcases last with ⟨rfl,rfl⟩ | ⟨a,v,mv,small,tail⟩
  · refine ⟨k+1,d.trans (.step (.drop _) (.refl _)),?_⟩
    have := Nat.le_trans kcap (Nat.mul_le_mul_right _
      (show potential e - potential ([],[]) + 1 ≤ potential e + span e + 1 by omega))
    rw [Nat.mul_succ]
    omega
  · have head := part.balanced bal
    have lt : span a < span e := by rwa [part.span_eq] at small
    obtain ⟨b,db,hb⟩ := tail.cubic_amortized seg dec (mv.balanced head) m (by omega)
    exact ⟨_,d.trans (.step (mv.piece head) db),pay_cubic p lt (dec mv head) kcap hb⟩
termination_by span e
decreasing_by exact lt

theorem Completion.len4 {s t : Sys} (seg : CubicPhase C) (dec : Decrease)
    (c : Completion e s t) (bal : Balanced (e::s)) :
    ∃ k, Derivation (e::s) t k ∧ k ≤ (2*(C+4)) * (span e+1)^4 := by
  obtain ⟨k,d,le⟩ := c.cubic_amortized seg dec bal _ (Nat.le_refl _)
  refine ⟨k,d,Nat.le_trans le ?_⟩
  have h := potential_span e
  have hi : 0 < (span e + 1)^3 := Nat.pow_pos (by omega)
  rw [Nat.pow_succ (span e+1) 3,Nat.mul_comm ((span e+1)^3) (span e+1),
    Nat.mul_mul_mul_comm 2 (C+4) (span e+1) _, Nat.add_mul (C) 4]
  exact Nat.mul_le_mul (by omega) (by omega)

theorem CubicPhase.shorten (seg : CubicPhase C) (dec : Decrease) :
    ShortenOne (2*(C+4)) 4 := by
  rintro s nonempty bal ⟨h,sol⟩
  obtain ⟨e,v,per,min⟩ := shortest s nonempty
  have bv := bal.perm per
  obtain ⟨t,c,sat⟩ := finish_selected e v h bv (sol.perm per)
  obtain ⟨k,d,cap⟩ := c.len4 seg dec bv
  obtain ⟨len,sz,good⟩ := c.control bv
  refine ⟨e,t,k,per.mem_iff.mpr List.mem_cons_self,min,.perm per d,cap,?_,?_,good,sat⟩
  · rw [len,per.length_eq,List.length_cons]
  · rwa [size_perm per]

private theorem Segment.cubic_le (m : Segment e f) (bal : Balanced (e::sys)) :
    Signed.potential f ≤ Signed.potential e := by
  have fin := m.balanced bal
  exact Blocks.potential_mono bal.order_nodup bal.order_perm fin.order_nodup
    fin.order_perm m.order_perm.1.length_eq (fun _ h => m.common h)

private def CubicTranscribe : Prop := ∀ {e f : Eqn} {s : Rauzy.State} {sys : Sys},
  Chunk e f → Rep e s → Ready f → Balanced (e::sys) →
    ∃ t a, Rauzy.Move s a t ∧ Rep f t

private theorem Legs.cubic_read (step : CubicTranscribe) (p : Legs e f) (src : Rep e s)
    (bal : Balanced (e::sys)) :
    ∃ g t as, Rauzy.Path s as t ∧ Rep g t ∧ Chunk g f := by
  induction p generalizing s with
  | last h => exact ⟨_,_,[],.nil _,src,h⟩
  | join h r _ ih =>
    obtain ⟨w,a,act,nxt⟩ := step h src r bal
    obtain ⟨g,t,as,p,q,last⟩ := ih nxt (h.segment.balanced bal)
    exact ⟨g,t,a::as,.cons act p,q,last⟩

private theorem cubic_charges {a b p q n m k : Nat} (left : a ≤ p) (right : q ≤ b)
    (size : n ≤ m) (le : k ≤ (a-b+1) * (C * n^3 + 1)) :
    k + 2 ≤ (p-q+1) * (C * (m+1)^3 + 3) := by
  have g := Nat.le_trans le (Nat.mul_le_mul (show a-b+1 ≤ p-q+1 by omega)
    (Nat.add_le_add_right (Nat.mul_le_mul_left C (Nat.pow_le_pow_left
      (show n ≤ m+1 by omega) 3)) 1))
  rw [Nat.mul_succ,Nat.mul_succ]
  omega

private theorem cubic_phases (step : CubicTranscribe) (prop : Rauzy.Appendix.Cubic C) : CubicPhase C := by
  intro e f sys seg bal
  refine ⟨seg.cubic_le bal,?_⟩
  have two : 2 ≤ (potential e - potential f + 1) * (C * (span e+1)^3 + 3) := by
    rw [Nat.succ_mul]; omega
  rcases seg.legs with eq | parts
  · subst f
    exact ⟨0,.refl _,Nat.zero_le _⟩
  cases parts with
  | last h => exact ⟨1,.step (h.piece bal) (.refl _),by omega⟩
  | @join _ mid _ h ready tail =>
    have start := h.segment.balanced bal
    obtain ⟨s,src⟩ := ready.rep start
    obtain ⟨g,t,as,p,dst,last⟩ := tail.cubic_read step src start
    have bp : Balanced (Rauzy.unpack s ([],[])::sys) := by rwa [src.unpack]
    obtain ⟨k,d,cap⟩ := p.cubic_path prop src.valid src.distinct bp
    have fin := p.balanced bp
    rw [src.unpack,dst.unpack] at d
    rw [dst.unpack] at fin
    have energy : Rauzy.fuel s ≤ potential e := by rw [Rauzy.fuel,←src.value]; exact h.segment.cubic_le bal
    have end_le : potential f ≤ Rauzy.fuel t := by rw [Rauzy.fuel,←dst.value]; exact last.segment.cubic_le fin
    have sz : s.1.length ≤ span e := h.segment.span_eq ▸ src.size
    exact ⟨k+1+1,.step (h.piece bal) (d.trans (.step (last.piece fin) (.refl _))),
      cubic_charges energy end_le sz cap⟩

theorem cubic_phase_bound (prop : Rauzy.Appendix.Cubic C) : CubicPhase C :=
  cubic_phases (fun run src dst bal => run.turn src dst bal) prop

/-- Local estimate for Lemma 12 from the cubic form of Proposition 11. Each complete run is a visible piece.
    Two incomplete runs are allowed per segment. -/
theorem cubic_shorten (prop : Rauzy.Appendix.Cubic C) :
    ShortenOne (2*(C+4)) 4 :=
  CubicPhase.shorten (cubic_phase_bound prop) (fun m h => m.paper_le h)

/-- Summing K(M/q)^4 over the selected equations gives the Lemma 12 bound. -/
theorem sharp_lemma12 (prop : Rauzy.Appendix.Cubic C) (s : Sys) (bal : Balanced s)
    (sat : ∃ h, Solves h s) :
    ∃ k, Pieces s k ∧ k ≤ 2 * (2*(C+4)) * (size s)^4 := by
  obtain ⟨k,p,sch⟩ := schedule_of_one (cubic_shorten prop) s (Nat.le_refl _) bal sat
  exact ⟨k,p,Series.schedule_bound sch (by decide)⟩

theorem sharp_balanced (prop : Rauzy.Appendix.Cubic C) : BalancedBound (2*(2*(C+4))) 4 := by
  intro s bal sat
  obtain ⟨k,steps,bound⟩ := sharp_lemma12 prop s bal sat
  obtain ⟨h,sol,cap⟩ := restore steps
  exact ⟨h,sol,Nat.le_trans (by omega : H h s ≤ 2 ^ k)
    (Nat.pow_le_pow_right (by decide) bound)⟩

end Qwe.Signed
