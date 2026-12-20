import Qwe.PaperChordProjection
import Qwe.InvColorCycles

/-! Lemma 19(1), the geometric choices of §§8.3 and 10.3. The
large-pair argument is entirely on the chord matrix. The final
compatibility lemma accepts the five-name predicate used by the
existing small transition checker. -/
namespace Qwe.Rauzy.PaperChord
open Select Promote Marked
variable {s : State} {i j : Nat}

namespace Board
variable (P : Board) {D : Chords.Diagram P.extra.length}

/-- §8.3. The restored three chords include the specified same-direction
pair. Both heads are retained, and the two tails remain empty. -/
theorem twist (v : Proper P.state) (hi : 6 ≤ mu P.state) (c : Clear P.state)
    (p : Shape P.state P.B.name P.C.name)
    (chart : Chart D P.extra.get P.word)
    (a : Fin P.extra.length) (same : D.same a = true) :
    ∃ t, Projects P.state t ∧ Q t ∧ Clear t ∧ Mem t (P.extra.get a) := by
  obtain ⟨d,ker,_,_,rank⟩ := P.rank v chart rfl
  obtain ⟨f,inj,at0,good⟩ := D.twist ker (by omega) a same
  obtain ⟨t,pr,vt,pm,sz,clear,base,_,one,_⟩ := P.principal v c p chart f inj
  refine ⟨t,pr,⟨vt,sz,one.mp good,(visible_of_base vt base).projects vt.1 vt.2.1⟩,
    clear,pm.mem_iff.mpr (List.mem_append_right _ (P.chosen_mem.mpr ⟨0,?_⟩))⟩
  rw [at0]

theorem seven (v : Proper P.state) (hi : 6 ≤ mu P.state) (c : Clear P.state)
    (p : Shape P.state P.B.name P.C.name) (chart : Chart D P.extra.get P.word)
    (a : Fin P.extra.length) (same : D.same a = true) : Marked.seven P.state := by
  obtain ⟨t,pr,q,_⟩ := P.twist v hi c p chart a same
  exact ⟨t,t,t,[],[],pr,q.2.1,.nil _,q,.nil _,Equivalent.refl _⟩

/-- §10.3. If there is no same-direction pair, two crossing chords
restore a single cycle on six names. -/
theorem crossing (v : Proper P.state) (hi : 6 ≤ mu P.state) (c : Clear P.state)
    (p : Shape P.state P.B.name P.C.name) (chart : Chart D P.extra.get P.word)
    (diag : ∀ a, D.same a = false) :
    ∃ t, Projects P.state t ∧ Proper t ∧ t.1.length = 6 ∧ Clear t ∧ Base t ∧ cycles t = 1 := by
  obtain ⟨d,ker,_,_,rank⟩ := P.rank v chart rfl
  obtain ⟨f,inj,_,good⟩ := D.alternating_pair ker (by omega) diag
  obtain ⟨t,pr,vt,_,sz,clear,base,_,one,_⟩ := P.principal v c p chart f inj
  exact ⟨t,pr,vt,sz,clear,base,one.mp good⟩

end Board

theorem first_split (v : Proper s) (hi : 6 ≤ mu s) (c : Clear s) (b : Base s) :
    Marked.seven s ∨
    ∃ t, Projects s t ∧ Proper t ∧ t.1.length = 6 ∧ Clear t ∧ Base t ∧ cycles t = 1 := by
  obtain ⟨i,j,p⟩ := b
  obtain ⟨P,rfl,rfl,rfl⟩ := decompose v c p
  obtain ⟨D,chart⟩ := P.index v.1
  by_cases h : ∃ a, D.same a = true
  · obtain ⟨a,same⟩ := h
    exact .inl (P.seven v hi c p chart a same)
  exact .inr (P.crossing v hi c p chart
    (fun a => Bool.eq_false_iff.mpr (fun hit => h ⟨a,hit⟩)))

/-- A one-cycle restoration of a single chord means its two visits
have equal orientation. -/
theorem same_of_one {n : Nat} (D : Chords.Diagram n) (a : Fin n)
    (inj : ∀ i j : Fin 1, (fun _ => a) i = (fun _ => a) j → i=j)
    (one : (D.restrict (fun _ => a) inj).Regular) : D.same a = true := by
  cases h : D.same a with
  | true => rfl
  | false =>
    have k : (D.restrict (fun _ => a) inj).Kernel (fun _ => true) := by
      intro i
      have e : List.finRange 1 = [i] := by
        rw [show i=0 from Subsingleton.elim _ _]
        decide
      simp [Chords.Diagram.dot,e,Chords.parity,Chords.Diagram.H,Chords.Diagram.restrict,h]
    exact Bool.noConfusion (one _ k 0)

/-- Convert the *five-name* checker result to the traversal condition.
The rank and the choice of two more indices are computed on H. -/
theorem project_seven_of_five (v : Proper s) (hi : 6 ≤ mu s) (c : Clear s) (f : Five s) :
    ∃ t, Projects s t ∧ Q t := by
  obtain ⟨i,j,e,p,o,ni,nj,full⟩ := f
  obtain ⟨P,rfl,rfl,rfl⟩ := decompose v c p
  have miss : e ∉ P.base := by
    have na : e ≠ P.A.name := o.2.1
    have nd : e ≠ P.D.name := o.2.2
    simp [Board.base,na,nd,ni,nj]
  have m := (List.mem_append.mp (P.top_perm.mem_iff.mp o.1)).resolve_left miss
  obtain ⟨a,rfl⟩ := List.mem_iff_get.mp m
  obtain ⟨D,chart⟩ := P.index v.1
  let pick := fun _ : Fin 1 => a
  have inj : ∀ i j, pick i = pick j → i=j := fun _ _ _ => Subsingleton.elim _ _
  obtain ⟨t,_,vt,pm,_,_,_,emb,reg,_⟩ := P.principal v c p chart pick inj
  have swap : (P.base ++ P.chosen pick).Perm
      [X P.state,Y P.state,P.B.name,P.C.name,P.extra.get a] := by
    change [P.A.name,P.B.name,P.C.name,P.D.name,P.extra.get a].Perm
      [P.A.name,P.D.name,P.B.name,P.C.name,P.extra.get a]
    exact .cons _ (List.perm_middle (l₁ := [P.B.name,P.C.name]))
  have inv : Inversion.Full (Inversion.mat t) (names t.1) :=
    (full.perm (pm.trans swap).symm).replace (fun _ m _ n => (emb.matrix m n).symm)
  have same := same_of_one D a inj (reg.mpr (Inversion.one_cycle vt inv))
  obtain ⟨t,pr,q,_⟩ := P.twist v hi c p chart a same
  exact ⟨t,pr,q⟩

theorem seven_of_five (v : Proper s) (hi : 6 ≤ mu s) (c : Clear s) (f : Five s) :
    Marked.seven s := by
  obtain ⟨t,pr,q⟩ := project_seven_of_five v hi c f
  exact ⟨t,t,t,[],[],pr,q.2.1,.nil _,q,.nil _,Equivalent.refl _⟩

end Qwe.Rauzy.PaperChord
