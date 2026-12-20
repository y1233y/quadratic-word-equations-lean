import Qwe.MarkerTrace
import Qwe.AssemblyCount

/-! Realizing a shortened transfer plan in a single strongly connected
component. An unchanged distribution travels by transport. A single
transfer uses at most three full runs. Original interleavings are
retained whenever the contracted path leaves its component. -/
namespace Qwe.Rauzy.Markers

abbrev Expand := State → Lists → State

structure Lift (F : Expand) : Prop where
  transport : ∀ {s t a A}, Proper s → Move s a t → Irred t → Clean (names s.1) A →
    Cost 1 (F s A) (F t A)
  transfer : ∀ {s t a A B}, Proper s → Move s a t → Irred t → Clean (names s.1) A →
    Shift (Dart s a) A B → Cost 3 (F s A) (F t B)

variable {F : Expand} {A B C : Lists} {s t u r : State} {a : Act} {as : List Act} {n k i : Nat}

theorem Reach.proper (p : Reach s t) (v : Proper s) (it : Irred t) : Proper t :=
  ⟨p.valid v.1,p.distinct v.2.1,it⟩

theorem Reach.len (p : Reach s t) : s.1.length = t.1.length := by
  simpa [names] using p.perm.length_eq

theorem Lift.bare (l : Lift F) (p : Path s as t) (v : Proper s) (it : Irred t)
    (ok : Clean (names s.1) A) : Cost as.length (F s A) (F t A) := by
  induction p with
  | nil => exact Assembly.zero _
  | cons m tail ih =>
    have vt := m.valid v.1
    have ir := tail.irred vt it
    rw [List.length_cons,Nat.add_comm]
    exact (l.transport v m ir ok).trans (ih ⟨vt,m.distinct,ir⟩ it (ok.perm m.1.order.1))

theorem Lift.travel (l : Lift F) (p : Reach s t) (v : Proper s) (it : Irred t)
    (ok : Clean (names s.1) A) :
    Cost (SmallSize.bound s.1.length) (F s A) (F t A) := by
  obtain ⟨_,q⟩ := p
  obtain ⟨_,path,le⟩ := SmallSize.shorten v.1 q
  exact (l.bare path v it ok).mono le

def paid (k : Nat) := SmallSize.bound k + 3 + SmallSize.bound k

theorem Lift.transferClosed (l : Lift F) (v : Proper r) (ok : Clean (names r.1) A)
    (h : Shift (Edges r) A B) :
    Cost (paid r.1.length) (F r A) (F r B) := by
  cases h with
  | @one A x i j e f b c z edge sign slot =>
    obtain ⟨s,a,t,out,m,back,dart⟩ := edge
    have reach := out.trans (.one m)
    have it := back.irred (reach.valid v.1) v.2.2
    have is := m.irred (out.valid v.1) it
    have turn := Shift.one (B := A) dart sign slot
    have second := l.transfer (out.proper v is) m it (ok.perm out.perm) turn
    have ok' := (turn.control (fun g => g.inside (out.valid v.1) (out.distinct v.2.1))
      (out.valid v.1).1 (ok.perm out.perm)).1
    have third := l.travel back (reach.proper v it) v.2.2 (ok'.perm m.1.order.1)
    rw [back.len] at third
    exact ((l.travel out v is ok).trans second).trans third

theorem Lift.round (l : Lift F) (v : Proper r) (ok : Clean (names r.1) A)
    (h : Plan (Edges r) n A B) :
    Cost (n * paid r.1.length) (F r A) (F r B) := by
  induction h with
  | idle => exact (Assembly.zero _).mono (Nat.zero_le _)
  | step one _ ih =>
    have ok' := (one.control (fun g => g.inside v.1 v.2.1) v.1.1 ok).1
    rw [Nat.succ_mul,Nat.add_comm]
    exact (l.transferClosed v ok one).trans (ih ok')

/-- An observed contracted path. The price for each original interval
comes from the length of its shuffle. No such charge is made for new
transport steps and one-marker transfers. -/
inductive Observed (F : Expand) (n : Nat) : State → Lists → State → Lists → Prop where
  | nil {s : State} {A : Lists} : Observed F n s A s A
  | cons {s t u : State} {A B C : Lists} {a : Act} : Move s a t → Batch s a A B → Cost n (F s A) (F t B) →
      Observed F n t B u C → Observed F n s A u C

theorem Observed.trace (p : Observed F n s A t B) : Trace s A t B := by
  induction p with
  | nil => exact .nil
  | cons m h _ _ ih => exact .cons m h ih

theorem Observed.reach (p : Observed F n s A t B) : Reach s t := p.trace.reach

theorem Observed.many (p : Observed F n s A t B) (l : Lift F)
    (back : Reach t s) (v : Proper s) (it : Irred t) (ok : Clean (names s.1) A)
    (multi : Multiple (Edges s)) :
    let m := mass (names s.1) A
    Cost (m * fee (names s.1) m * paid s.1.length + SmallSize.bound s.1.length) (F s A) (F t B) := by
  have plan := p.trace.reduce back v.1 v.2.1 ok multi
  have ok' := (p.trace.control v.1 v.2.1 ok).1.perm back.perm
  exact (l.round v ok plan).trans (l.travel p.reach v it ok')

theorem Observed.firstChange (p : Observed F n s A t B) :
    A = B ∨ ∃ u w D a, Reach s u ∧ Move u a w ∧ Batch u a A D ∧
      A ≠ D ∧ Cost n (F u A) (F w D) ∧ Observed F n w D t B := by
  induction p with
  | nil => exact .inl rfl
  | @cons s t u A B C a m h price tail ih =>
    by_cases same : A = B
    · subst B
      rcases ih with eq|⟨z,w,D,b,out,g,tr,ne,c,p⟩
      · exact .inl eq
      · exact .inr ⟨z,w,D,b,(Reach.one m).trans out,g,tr,ne,c,p⟩
    · exact .inr ⟨s,t,B,a,.refl _,m,h,same,price,tail⟩

private theorem few {s : State} {A : Lists}
    (p : Observed F n s A t B) (l : Lift F)
    (vr : Proper r) (out : Reach r s) (back : Reach t r)
    (only : ∀ {j}, Active (Edges r) j → j = i)
    (ok : Clean (names s.1) A) :
    Cost (((A i).length+1) * (SmallSize.bound r.1.length + n)) (F s A) (F t B) := by
  have vs := out.proper vr ((p.reach.trans back).irred (out.valid vr.1) vr.2.2)
  rcases p.firstChange with eq|⟨u,w,D,a,pre,m,batch,diff,one,tail⟩
  · subst B
    have h := l.travel p.reach vs (back.irred (p.reach.valid vs.1) vr.2.2) ok
    rw [←out.len] at h
    exact h.mono (by rw [Nat.succ_mul]; omega)
  · have toU := out.trans pre
    have toW := toU.trans (.one m)
    have fromW := tail.reach.trans back
    have vu := toU.proper vr (((Reach.one m).trans fromW).irred (toU.valid vr.1) vr.2.2)
    have sh := l.travel pre vs vu.2.2 ok
    rw [←out.len] at sh
    have ok' := ((batch.control vu.1 vu.2.1 (ok.perm pre.perm)).1.perm m.1.order.1)
    obtain ⟨_,plan⟩ := batch
    have inc : Sub (Dart u a) (Edges r) := fun h => ⟨u,a,w,toU,m,fromW,h⟩
    have lt := ((plan.map inc).drop (ns := names r.1)
      (fun g => g.inside vr.1 vr.2.1) only).resolve_left diff
    have rest := few tail l vr toW back only ok'
    apply ((sh.trans one).trans rest).mono
    rw [Nat.add_comm,←Nat.succ_mul]
    apply Nat.mul_le_mul_right
    omega
termination_by (A i).length

theorem Observed.single (p : Observed F n s A t B) (l : Lift F) (back : Reach t s)
    (v : Proper s) (ok : Clean (names s.1) A) (one : ¬Multiple (Edges s)) :
    Cost ((mass (names s.1) A + 1) * (SmallSize.bound s.1.length + n)) (F s A) (F t B) := by
  obtain ⟨i,only⟩ : ∃ i, ∀ {j}, Active (Edges s) j → j = i := by
    by_cases h : ∃ k, Active (Edges s) k
    · obtain ⟨k,g⟩ := h
      exact ⟨k,fun {j} a => Classical.byContradiction fun ne => one ⟨j,k,a,g,ne⟩⟩
    · exact ⟨0,fun {j} a => False.elim (h ⟨j,a⟩)⟩
  have cap : (A i).length ≤ mass (names s.1) A := by
    by_cases hi : i ∈ names s.1
    · exact row_bound hi
    · rw [ok.1 _ hi]; exact Nat.zero_le _
  exact (few p l v (.refl _) back only ok).mono (Nat.mul_le_mul_right _ (Nat.succ_le_succ cap))

end Qwe.Rauzy.Markers
