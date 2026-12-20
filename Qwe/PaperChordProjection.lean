import Qwe.PaperChordShape

/-! Restore any chosen set of chords to the four-name pair. The
resulting state is a genuine projection with its gaps, and has the
same kernel as the indicated principal submatrix. -/
namespace Qwe.Rauzy.PaperChord.Board
open Select Promote Marked
variable {m n : Nat} {k : Nat → Bool}
variable (P : Board)

def trim (k : Nat → Bool) : Board :=
  { P with
    U := P.U.filter (survive k)
    V := P.V.filter (survive k)
    W := P.W.filter (survive k)
    R := P.R.filter (survive k)
    S := P.S.filter (survive k)
    T := P.T.filter (survive k) }

theorem word_trim (k : Nat → Bool) : (P.trim k).word = P.word.filter (survive k) := by
  unfold word trim survive
  simp [backward,List.filter_map,List.filter_reverse,turn,Function.comp_def]

theorem state_trim (ok : ∀ i ∈ P.base, k i = true) : (P.trim k).state = restrictTo k P.state := by
  have a := ok P.A.name (by simp [base])
  have b := ok P.B.name (by simp [base])
  have c := ok P.C.name (by simp [base])
  have d := ok P.D.name (by simp [base])
  unfold trim survive
  simp [state,restrictTo,a,b,c,d]

def chosen (f : Fin m → Fin P.extra.length) := (List.finRange m).map (P.extra.get ∘ f)

theorem chosen_mem {f : Fin m → Fin P.extra.length} {i : Nat} :
    i ∈ P.chosen f ↔ ∃ a, P.extra.get (f a) = i := by simp [chosen]

variable {D : Chords.Diagram P.extra.length}
private theorem selection (v : Valid P.state)
    (chart : Chart D P.extra.get P.word) (f : Fin m → Fin P.extra.length)
    (inj : ∀ i j, f i = f j → i=j) :
    (P.base ++ P.chosen f).Nodup ∧ P.base ++ P.chosen f ⊆ names P.state.1 := by
  have nd : (P.chosen f).Nodup := List.Pairwise.map _
    (fun i j ne e => ne (inj i j (chart.uniq (f i) (f j) e))) (List.nodup_finRange m)
  have sub : P.chosen f ⊆ P.extra := by
    intro x mx
    obtain ⟨a,rfl⟩ := (P.chosen_mem).mp mx
    exact P.extra.get_mem _
  obtain ⟨b,_,e,_⟩ := P.partition v
  refine ⟨List.nodup_append.mpr ⟨b,nd,?_⟩,?_⟩
  · intro i mi j mj eq
    subst j
    exact e i mi (sub mj)
  · intro i hi
    apply P.top_perm.mem_iff.mpr
    exact List.mem_append.mpr ((List.mem_append.mp hi).imp_right (fun h => sub h))

private theorem restricts (v : Proper P.state) (c : Clear P.state)
    (h : Shape P.state P.B.name P.C.name)
    {q : List Nat} (nd : q.Nodup) (sub : q ⊆ names P.state.1) (inc : P.base ⊆ q) :
    ∃ t, Projects P.state t ∧ Proper t ∧ (names t.1).Perm q ∧
      blank t = blank (P.trim (keep P.state q)).state ∧ Clear t ∧ Base t ∧ Emb t P.state id := by
  have mx : X P.state ∈ q := inc (show P.A.name ∈ P.base by simp [base])
  have my : Y P.state ∈ q := inc (show P.D.name ∈ P.base by simp [base])
  have inside : ∀ i ∈ q, Inside P.state i := fun i m => c.inside v i (sub m)
  obtain ⟨a,b⟩ := ready v q
  obtain ⟨t,d,pr⟩ := Projection.project (keep P.state q) v.1 v.2.1 a b
  have hit (i : Nat) (m : i ∈ P.base) : keep P.state q i = true := by
    simp [keep,kept,inc m]
  have eq : Bare (cut P.state q) t := by
    rw [cut,Bare,pr.blank_restrict]
    exact .refl _
  have vt : Proper t := ⟨pr.valid,pr.distinct,eq.irred
    (h.restore_irred v (inc (by simp [base])) (inc (by simp [base])) inside)⟩
  have big : Valid (expandState d t) := by rw [pr.exactRows]; exact v.1
  have emb := Emb.expand vt big
  rw [pr.exactRows] at emb
  have perm : (names t.1).Perm q := by
    apply (List.perm_ext_iff_of_nodup pr.valid.1 nd).mpr
    intro i
    rw [pr.left,List.mem_filter,keep,decide_eq_true_eq,kept,List.mem_cons,List.mem_cons]
    exact ⟨fun z => z.2.elim (fun e => e.symm ▸ mx)
      (fun z => z.elim (fun e => e.symm ▸ my) id),fun m => ⟨sub m,.inr (.inr m)⟩⟩
  refine ⟨t,⟨_,_,a,b,pr⟩,vt,perm,?_,emb.pull_clear vt c,
    ⟨_,_,emb.pull vt h (perm.mem_iff.mpr (inc (by simp [base])))
      (perm.mem_iff.mpr (inc (by simp [base])))⟩,emb⟩
  rw [P.state_trim hit,pr.blank_restrict]

theorem principal (v : Proper P.state) (c : Clear P.state)
    (p : Shape P.state P.B.name P.C.name)
    (chart : Chart D P.extra.get P.word) (f : Fin m → Fin P.extra.length)
    (inj : ∀ i j, f i = f j → i=j) :
    ∃ t, Projects P.state t ∧ Proper t ∧ (names t.1).Perm (P.base ++ P.chosen f) ∧
      t.1.length = 4 + m ∧ Clear t ∧ Base t ∧ Emb t P.state id ∧
      ((D.restrict f inj).Regular ↔ cycles t = 1) ∧
      Chords.Exactly (D.restrict f inj).Kernel (2^(cycles t - 1)) := by
  let q := P.base ++ P.chosen f
  let k := keep P.state q
  obtain ⟨nd,sub⟩ := P.selection v.1 chart f inj
  obtain ⟨t,pr,vt,pm,eq,cl,ba,emb⟩ := P.restricts v c p nd sub (List.subset_append_left ..)
  have live (e : Fin P.extra.length) : k (P.extra.get e) = true ↔ ∃ a, f a=e := by
    have off : P.extra.get e ∉ P.base :=
      fun hit => (P.partition v.1).2.2.1 _ hit (P.extra.get_mem _)
    have nx : P.extra.get e ≠ X P.state :=
      fun eq => off (eq.symm ▸ (show X P.state ∈ P.base from List.mem_cons_self))
    have ny : P.extra.get e ≠ Y P.state := by
      intro eq
      apply off; rw [eq]
      exact (show P.D.name ∈ P.base by simp [base])
    simp only [k,q,keep,kept,decide_eq_true_eq,List.mem_cons,nx,ny,false_or,
      List.mem_append,off,P.chosen_mem]
    exact ⟨fun ⟨a,h⟩ => ⟨a,chart.uniq _ _ h⟩,fun ⟨a,h⟩ => ⟨a,by rw [h]⟩⟩
  obtain ⟨E,showing,matrix⟩ := chart.filter f inj live
  rw [←P.word_trim] at showing
  have color := (P.trim k).colors_of_blank vt eq showing
  have same : E.Kernel = (D.restrict f inj).Kernel := by
    unfold Chords.Diagram.Kernel Chords.Diagram.dot
    rw [matrix]
  have reg := E.regular_iff_one color
  unfold Chords.Diagram.Regular at reg
  rw [same] at reg
  have card := (E.nullity_of_count color).2
  rw [same] at card
  refine ⟨t,pr,vt,pm,?_,cl,ba,emb,reg,card⟩
  have len := pm.length_eq
  simp [names,base,chosen] at len
  omega

end Qwe.Rauzy.PaperChord.Board
