import Qwe.PaperPotential
import Qwe.PaperPotentialSeries
import Qwe.PaperElementary
import Qwe.PaperPieces

/-!
§5.4. Carry the component potential through the entire argument.
The original shortening and scheduling lemmas remain available independently.
The proof here uses the same checkpoints, shortening within one fixed
component, and concatenation of pieces, but counts all changes of
component by the inversion graph and sums the final finite series.
-/
namespace Qwe.Rauzy

variable {s t u : State} {as : List Act} {a : Act}
  {m : Signed.Eqn} {sys : Signed.Sys} {k n C : Nat}

theorem Path.paper_le (p : Path s as t) (v : Valid s) : fuel t ≤ fuel s := by
  have w := p.valid v
  exact Signed.Blocks.potential_mono v.1 v.2 w.1 w.2 p.order.1.length_eq (p.keeps v)

theorem Move.paper_lt (m : Move s a t) (v : Valid s) (le : k ≤ s.1.length)
    (lost : ¬Signed.Common (names s.1) (names s.2) k)
    (gain : Signed.Common (names t.1) (names t.2) k) : fuel t < fuel s := by
  have w := m.valid v
  exact Signed.Blocks.potential_strict v.1 v.2 w.1 w.2 m.1.order.1.length_eq
    ((Path.cons m (.nil _)).keeps v) (by simpa [names] using le) lost gain

/-- Each positive common prefix at the end is at least as long as
the shortest positive common prefix at the start. Along a path, old
common prefixes survive, so this records exactly a fixed first block. -/
def SameFirst (s t : State) : Prop :=
  ∀ k, 0 < k → k ≤ s.1.length → Signed.Common (names t.1) (names t.2) k →
    ∃ j, 0 < j ∧ j ≤ k ∧ Signed.Common (names s.1) (names s.2) j

theorem SameFirst.refl (s : State) : SameFirst s s := fun k hk _ h => ⟨k,hk,Nat.le_refl _,h⟩

theorem SameFirst.trans (h : SameFirst s t) (g : SameFirst t u) (len : s.1.length = t.1.length) :
    SameFirst s u := by
  intro k hk cap cm
  obtain ⟨j,hj,le,b⟩ := g k hk (len ▸ cap) cm
  obtain ⟨i,hi,sub,c⟩ := h j hj (by omega) b
  exact ⟨i,hi,by omega,c⟩


/-- Split the original word of actions at its first step creating a
common prefix shorter than every earlier positive common prefix. -/
theorem Path.splitFirst (p : Path s as t) (v : Valid s) :
    SameFirst s t ∨ ∃ u w bs cs a, as = bs ++ a :: cs ∧
      Path s bs u ∧ Move u a w ∧ Path w cs t ∧ SameFirst s u ∧
      ∃ k, 0 < k ∧ k ≤ u.1.length ∧ ¬ Signed.Common (names u.1) (names u.2) k ∧
        Signed.Common (names w.1) (names w.2) k := by
  induction p with
  | nil => exact .inl (.refl _)
  | @cons s u t a as h p ih =>
    by_cases keep : SameFirst s u
    · have len : s.1.length = u.1.length := (Path.cons h (.nil _)).length
      rcases ih (h.valid v) with still | ⟨l,w,bs,cs,b,e,q,f,r,g,k⟩
      · exact .inl (keep.trans still len)
      · exact .inr ⟨l,w,a::bs,cs,b,congrArg (List.cons a) e,
          .cons h q,f,r,keep.trans g len,k⟩
    · simp only [SameFirst,Classical.not_forall] at keep
      obtain ⟨k,hk,cap,after,before⟩ := keep
      exact .inr ⟨s,u,[],as,a,rfl,.nil s,h,p,.refl _,k,hk,cap,fun c => before ⟨k,hk,Nat.le_refl _,c⟩,after⟩

theorem SameFirst.budget (h : SameFirst s t) (prop : Proposition11 C) (p : Path s as t)
    (v : Valid s) (d : Distinct s) (bal : Signed.Balanced (unpack s m :: sys)) :
    ∃ l, Signed.Derivation (unpack s m :: sys) (unpack t m :: sys) l ∧ l ≤ C * s.1.length^12 := by
  obtain ⟨k,hk,cap,cm,min⟩ := first_component v d
  obtain ⟨bs,r,eq1,eq2⟩ := p.restrict v d hk cap cm
  have i : Irred (front t k) := front_irred (by
    intro j hj lt c
    obtain ⟨i,hi,le,old⟩ := h j hj (by omega) c
    exact min i hi (by omega) old)
  exact restricted_budget prop v d hk cm r i (by simp [rest,eq1,eq2]) bal

theorem Path.unpack_span (p : Path s as t) (bal : Signed.Balanced (unpack s m :: sys)) :
    Signed.span (unpack t m) = Signed.span (unpack s m) := by
  induction p with
  | nil => rfl
  | cons step _ ih =>
    obtain ⟨_,_,expanded⟩ := (step.block m).elementary bal
    exact (ih ((step.block m).balanced bal)).trans expanded.span_eq

theorem Path.paper_budget {s t : State} {as : List Act} (p : Path s as t) (prop : Proposition11 C)
    (v : Valid s) (d : Distinct s) (bal : Signed.Balanced (unpack s m :: sys)) :
    ∃ l, Signed.Derivation (unpack s m :: sys) (unpack t m :: sys) l ∧
      l ≤ (fuel s - fuel t + 1) * (C * s.1.length^12 + Signed.span (unpack s m)) := by
  rcases p.splitFirst v with st | ⟨u,w,bs,cs,b,_,before,step,after,st,k,_,cap,lost,gain⟩
  · obtain ⟨l,der,le⟩ := st.budget prop p v d bal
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
    obtain ⟨l,der,le⟩ := st.budget prop before v d bal
    obtain ⟨j,last,bound⟩ := after.paper_budget prop vw step.distinct ((step.block m).balanced xu)
    -- Retain this particular move including the full losing gap.
    obtain ⟨n,paid,extensions⟩ := (step.block m).cost xu
    have prior := before.append (.cons step (.nil _))
    rw [←prior.length,prior.unpack_span bal] at bound
    rw [before.unpack_span bal] at paid
    refine ⟨_,der.trans (extensions.trans last),?_⟩
    have more := Nat.mul_le_mul_right (C * s.1.length^12 + Signed.span (unpack s m))
      (show fuel w - fuel t + 1 + 1 ≤ fuel s - fuel t + 1 by omega)
    rw [Nat.succ_mul] at more
    omega
termination_by fuel s
decreasing_by exact lt
end Qwe.Rauzy

namespace Qwe.Signed
variable {e f g : Eqn} {s t : Rauzy.State} {sys : Sys} {C : Nat}

private theorem Segment.paper_le (m : Segment e f) (bal : Balanced (e::sys)) :
    Signed.potential f ≤ Signed.potential e := by
  have fin := m.balanced bal
  exact Blocks.potential_mono bal.order_nodup bal.order_perm fin.order_nodup
    fin.order_perm m.order_perm.1.length_eq (fun _ h => m.common h)

theorem Move.paper_le {r : Sys} (m : Move e sys f r) (bal : Balanced (e::sys)) :
    Signed.potential f ≤ Signed.potential e := by
  rcases m.orders bal with tr | ⟨l,r⟩
  · have fin := m.balanced bal
    exact Blocks.potential_mono bal.order_nodup bal.order_perm fin.order_nodup
      fin.order_perm tr.order_perm.1.length_eq (fun _ h => tr.common h)
  · rw [Signed.potential,l,r]
    exact Blocks.potential_filter bal.order_nodup bal.order_perm _

private def PaperTranscribe : Prop := ∀ {e f : Eqn} {s : Rauzy.State} {sys : Sys},
  Chunk e f → Rep e s → Ready f → Balanced (e::sys) →
    ∃ t a, Rauzy.Move s a t ∧ Rep f t

/-- An incomplete end can also be empty when the endpoint is a checkpoint. -/
private def EndPiece (e f : Eqn) : Prop := e = f ∨ Chunk e f

private theorem EndPiece.segment (h : EndPiece e f) : Segment e f := by
  rcases h with rfl | c
  · exact .refl _
  · exact c.segment

private theorem EndPiece.cost (h : EndPiece e f) (bal : Balanced (e::sys)) :
    ∃ k ≤ span e, Derivation (e::sys) (f::sys) k := by
  rcases h with rfl | c
  · exact ⟨0,Nat.zero_le _,.refl _⟩
  · exact c.cost bal

/-- Include the move to the final point whenever it is a checkpoint. -/
private theorem Legs.paper_read (step : PaperTranscribe) (p : Legs e f) (src : Rep e s)
    (bal : Balanced (e::sys)) :
    ∃ g t as, Rauzy.Path s as t ∧ Rep g t ∧ EndPiece g f := by
  induction p generalizing s with
  | @last u v h =>
    by_cases ready : Ready v
    · obtain ⟨t,a,act,dst⟩ := step h src ready bal
      exact ⟨_,_,[a],.cons act (.nil _),dst,.inl rfl⟩
    exact ⟨_,_,[],.nil _,src,.inr h⟩
  | join h r _ ih =>
    obtain ⟨w,a,act,nxt⟩ := step h src r bal
    obtain ⟨g,t,as,p,q,last⟩ := ih nxt (h.segment.balanced bal)
    exact ⟨g,t,a::as,.cons act p,q,last⟩

/-- Each interval costs at most one shortened irreducible path, one
exceptional move, and the two incomplete ends. The last three terms
are counted in elementary operations on the original equation. -/
def PaperPhase (C : Nat) : Prop :=
  ∀ {e f : Eqn} {s : Sys}, Segment e f → Balanced (e::s) →
    potential f ≤ potential e ∧
    ∃ k, Derivation (e::s) (f::s) k ∧
      k ≤ (potential e - potential f + 1) * (C * (span e+1)^12 + 3 * span e)

private theorem paper_charges {a b p q n m k i j : Nat} (left : a ≤ p) (right : q ≤ b)
    (size : n ≤ m) (x : i ≤ m) (y : j ≤ m)
    (le : k ≤ (a-b+1) * (C * n^12 + m)) :
    i + (k + j) ≤ (p-q+1) * (C * (m+1)^12 + 3 * m) := by
  have g := Nat.le_trans le (Nat.mul_le_mul (show a-b+1 ≤ p-q+1 by omega)
    (Nat.add_le_add_right (Nat.mul_le_mul_left C (Nat.pow_le_pow_left
      (show n ≤ m+1 by omega) 12)) m))
  have z : m ≤ (p-q+1)*m := Nat.le_mul_of_pos_left _ (by omega)
  rw [Nat.mul_add] at g
  rw [Nat.mul_add,Nat.mul_left_comm (p-q+1) 3]
  omega

private theorem paper_phases (step : PaperTranscribe) (prop : Rauzy.Proposition11 C) : PaperPhase C := by
  intro e f sys seg bal
  refine ⟨seg.paper_le bal,?_⟩
  rcases seg.legs with eq | parts
  · subst f
    exact ⟨0,.refl _,Nat.zero_le _⟩
  have center (mid : Eqn) (h : EndPiece e mid) (ready : Ready mid)
      (tail : mid = f ∨ Legs mid f) :
      ∃ k, Derivation (e::sys) (f::sys) k ∧
        k ≤ (potential e - potential f + 1) * (C * (span e+1)^12 + 3 * span e) := by
    have start := h.segment.balanced bal
    obtain ⟨s,src⟩ := ready.rep start
    obtain ⟨g,t,as,p,dst,last⟩ :
        ∃ g t as, Rauzy.Path s as t ∧ Rep g t ∧ EndPiece g f := by
      rcases tail with eq | rest
      · exact ⟨_,_,[],.nil _,src,.inl eq⟩
      · exact rest.paper_read step src start
    have bp : Balanced (Rauzy.unpack s ([],[])::sys) := by rwa [src.unpack]
    obtain ⟨k,d,cap⟩ := p.paper_budget prop src.valid src.distinct bp
    have fin := p.balanced bp
    rw [src.unpack,dst.unpack] at d
    rw [src.unpack,h.segment.span_eq] at cap
    rw [dst.unpack] at fin
    have energy : Rauzy.fuel s ≤ potential e := by rw [Rauzy.fuel,←src.value]; exact h.segment.paper_le bal
    have end_le : potential f ≤ Rauzy.fuel t := by rw [Rauzy.fuel,←dst.value]; exact last.segment.paper_le fin
    have sz : s.1.length ≤ span e := h.segment.span_eq ▸ src.size
    obtain ⟨_,x,head⟩ := h.cost bal
    obtain ⟨_,y,finish⟩ := last.cost fin
    rw [←last.segment.span_eq,seg.span_eq] at y
    exact ⟨_,head.trans (d.trans finish),paper_charges energy end_le sz x y cap⟩

  by_cases first : Ready e
  · exact center e (.inl rfl) first (.inr parts)
  cases parts with
  | last h =>
    by_cases final : Ready f
    · exact center f (.inr h) final (.inl rfl)
    obtain ⟨i,x,d⟩ := h.cost bal
    exact ⟨i,d,by rw [Nat.succ_mul]; omega⟩
  | join h ready tail => exact center _ (.inr h) ready (.inr tail)

theorem paper_phase_bound (prop : Rauzy.Proposition11 C) : PaperPhase C :=
  paper_phases (fun run src dst bal => run.turn src dst bal) prop

/-- The sum over segments contains one term per size decrease and
one per unit of the inversion-graph potential. The elementary work
thus contributes at most (2m+1)(3m+1) for an initial length m. -/
theorem Completion.paper_amortized {e : Eqn} {s t : Sys} (seg : PaperPhase C)
    (c : Completion e s t) (bal : Balanced (e::s)) (m : Nat) (cap : span e ≤ m) :
    ∃ k, Derivation (e::s) t k ∧
      k ≤ (potential e + span e + 1) * (C * (m+1)^12 + 3*m + 1) := by
  obtain ⟨f,part,last⟩ := c.factor bal
  obtain ⟨p,k,d,lim⟩ := seg part bal
  let rate := C * (m+1)^12 + 3*m
  have bound : k ≤ (potential e - potential f + 1) * rate :=
    Nat.le_trans lim (Nat.mul_le_mul_left _ (Nat.add_le_add
      (Nat.mul_le_mul_left C (Nat.pow_le_pow_left (Nat.succ_le_succ cap) 12))
      (Nat.mul_le_mul_left _ cap)))
  have paid : k+1 ≤ (potential e - potential f + 1) * (rate+1) := by
    rw [Nat.mul_succ]; omega
  rcases last with ⟨rfl,rfl⟩ | ⟨a,v,mv,small,tail⟩
  · exact ⟨_,d.trans (.step (.drop _) (.refl _)),
      Nat.le_trans paid (Nat.mul_le_mul_right (rate+1) (by omega))⟩
  · have head := part.balanced bal
    have lt : span a < span e := by rwa [part.span_eq] at small
    have mono := mv.paper_le head
    obtain ⟨b,db,hb⟩ := tail.paper_amortized seg (mv.balanced head) m (by omega)
    change b ≤ _ * (rate+1) at hb
    have both := Nat.add_le_add paid hb
    rw [←Nat.add_mul] at both
    refine ⟨_,d.trans (.step (mv.piece head) db),?_⟩
    rw [show k + (b+1) = k+1+b by omega]
    exact Nat.le_trans both (Nat.mul_le_mul_right (rate+1) (by omega))
termination_by span e
decreasing_by exact lt

theorem paper_shorten (prop : Rauzy.Proposition11 C) :
    ShortenOne (2*(C+4)) 13 := by
  rintro s nonempty bal ⟨h,sol⟩
  obtain ⟨e,v,per,min⟩ := shortest s nonempty
  have bv := bal.perm per
  obtain ⟨t,c,sat⟩ := finish_selected e v h bv (sol.perm per)
  obtain ⟨k,d,le⟩ := c.paper_amortized (paper_phase_bound prop) bv _ (Nat.le_refl _)
  obtain ⟨len,sz,good⟩ := c.control bv
  refine ⟨e,t,k,per.mem_iff.mpr List.mem_cons_self,min,.perm per d,Nat.le_trans le ?_,?_,?_,good,sat⟩
  · have h := potential_span e
    have hi : span e+1 ≤ (span e + 1)^12 := by
      calc
        _ = (span e+1)^1 := by simp
        _ ≤ _ := Nat.pow_le_pow_right (by omega) (by decide)
    change _ ≤ 2*(C+4) * (span e+1)^13
    rw [Nat.pow_succ (span e+1) 12,Nat.mul_comm ((span e+1)^12) (span e+1),
      Nat.mul_mul_mul_comm 2 (C+4) (span e+1) _,Nat.add_mul C 4]
    exact Nat.mul_le_mul (by omega) (by omega)
  · rw [len,per.length_eq,List.length_cons]
  · rwa [size_perm per]

/-- Summing K(M/q)^13 over the selected equations gives the Lemma 12 bound. -/
theorem paper_lemma12 (prop : Rauzy.Proposition11 C) (s : Sys) (bal : Balanced s)
    (sat : ∃ h, Solves h s) :
    ∃ k, PaperPieces s k ∧ k ≤ 2 * (2*(C+4)) * (size s)^13 := by
  obtain ⟨k,p,sch⟩ := schedule_of_one (paper_shorten prop) s (Nat.le_refl _) bal sat
  exact ⟨k,p.toPaper bal,Series.schedule_bound sch (by decide)⟩

theorem paper_balanced (prop : Rauzy.Proposition11 C) : BalancedBound (2*(2*(C+4))) 13 := by
  intro s bal sat
  obtain ⟨k,steps,bound⟩ := paper_lemma12 prop s bal sat
  obtain ⟨h,sol,cap⟩ := restore (steps.certify bal)
  exact ⟨h,sol,Nat.le_trans (by omega : H h s ≤ 2 ^ k)
    (Nat.pow_le_pow_right (by decide) bound)⟩

end Qwe.Signed
