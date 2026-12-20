import Qwe.PromoteExpand
import Qwe.SelectGlobal
import Qwe.InvColor
import Qwe.Pivot

/-! Project only onto names inside the two opposing heads, so that
the resulting state is irreducible. The signed inversion matrix
restricts to the principal submatrix indexed by the selected names. -/
namespace Qwe.Rauzy.Promote
open Select Inversion

variable {s t : State} {q : List Nat} {i j e : Nat}

theorem Clear.inside (c : Clear s) (v : Proper s) (i : Nat) (m : Mem s i) : Inside s i := by
  refine ⟨m, fun o => o.2.1 ?_⟩
  exact Nat.lt_of_le_of_ne (c.1 i m) (u_ne m (y_mem v) o.1.2.2)

theorem arm_of_not_clear (v : Proper s) (h : ¬ Clear s) : ∃ i, Arm s i := by
  apply Classical.byContradiction
  intro empty
  have ends := ends_of_no_arm v empty
  exact h ⟨fun i m => (ends i m).1,fun i m => (ends i m).2⟩

private theorem pick_irred (v : Proper s) (nd : q.Nodup) (mx : X s ∈ q) (my : Y s ∈ q)
    (inside : ∀ i ∈ q, Inside s i) (good : Irred (cut s q)) :
    ∃ t, Marked.Projects s t ∧ Proper t ∧ (names t.1).Perm q ∧ Emb t s id := by
  obtain ⟨a,b⟩ := ready v q
  obtain ⟨t,d,m⟩ := Projection.project (keep s q) v.1 v.2.1 a b
  have eq : Bare (cut s q) t := by
    rw [cut,Bare,m.blank_restrict]
    exact .refl _
  have vt : Proper t := ⟨m.valid,m.distinct,eq.irred good⟩
  refine ⟨t,⟨_,_,a,b,m⟩,vt,?_,?_⟩
  · apply (List.perm_ext_iff_of_nodup m.valid.1 nd).mpr
    intro i
    rw [m.left,List.mem_filter,keep,decide_eq_true_eq,kept]
    constructor
    · rintro ⟨_,p⟩
      simp only [List.mem_cons] at p
      rcases p with rfl|rfl|p
      · exact mx
      · exact my
      · exact p
    · exact fun h => ⟨(inside i h).1,by simp [h]⟩
  · have big : Valid (expandState d t) := by rw [m.exactRows]; exact v.1
    have emb := Emb.expand vt big
    rwa [m.exactRows] at emb

theorem pick (v : Proper s) (nd : q.Nodup) (mx : X s ∈ q) (my : Y s ∈ q)
    (inside : ∀ i ∈ q, Inside s i) :
    ∃ t, Marked.Projects s t ∧ Proper t ∧ (names t.1).Perm q ∧ Emb t s id :=
  pick_irred v nd mx my inside (inner_irred v inside)

/-- Restrict common prefix sets to P, then check each extra name. -/
theorem Shape.restore_irred (p : Shape s i j) (v : Proper s) (mi : i ∈ q) (mj : j ∈ q)
    (inside : ∀ z ∈ q, Inside s z) : Irred (cut s q) := by
  have base : Irred (cut s [i,j]) := inner_irred v
    (by simp [inside_both p.one,inside_both p.two])
  exact Select.restore_irred v (by simp [mi,mj]) base (fun z m _ => inside z m)

theorem Shape.pick (p : Shape s i j) (v : Proper s) (nd : q.Nodup)
    (mx : X s ∈ q) (my : Y s ∈ q) (mi : i ∈ q) (mj : j ∈ q)
    (inside : ∀ z ∈ q, Inside s z) :
    ∃ t, Marked.Projects s t ∧ Proper t ∧ (names t.1).Perm q ∧ Emb t s id :=
  pick_irred v nd mx my inside (p.restore_irred v mi mj inside)

private theorem large (v : Proper s) (h : 6 ≤ Marked.mu s) :
    ∀ p, p ⊆ names s.1 → p.length ≤ 6 → ¬ Spans (mat s) (names s.1) p := by
  intro p _ le sp
  have low := span_bound v sp
  have hi := (Marked.high_iff v.1 v.2.1 (by decide : 0 < 6)).mp h
  omega

theorem grow (v : Proper s) (h : 6 ≤ Marked.mu s) (c : Clear s) (p : Shape s i j)
    (sub : q ⊆ names s.1) (nd : q.Nodup) (incl : [X s,Y s,i,j] ⊆ q)
    (full : Full (mat s) q) (le : q.length ≤ 5) :
    ∃ t, Marked.Projects s t ∧ Proper t ∧ t.1.length = q.length + 2 ∧
      Clear t ∧ Base t ∧ Full (mat t) (names t.1) := by
  obtain ⟨r,inc,sm,nr,fr,len⟩ :=
    grow_pair v.1.1 (symmetric v) nd sub full (large v h) le
  have keep4 : [X s,Y s,i,j] ⊆ r := fun _ m => inc (incl m)
  obtain ⟨t,pr,vt,perm,emb⟩ := pick v nr (keep4 (by simp)) (keep4 (by simp))
    (fun k m => c.inside v k (sm m))
  have mi : Mem t i := perm.mem_iff.mpr (keep4 (by simp))
  have mj : Mem t j := perm.mem_iff.mpr (keep4 (by simp))
  refine ⟨t,pr,vt,?_,emb.pull_clear vt c,⟨i,j,emb.pull vt p mi mj⟩,?_⟩
  · simpa [names] using perm.length_eq.trans len
  · exact (fr.perm perm.symm).replace (fun _ m _ n => (emb.matrix m n).symm)

end Qwe.Rauzy.Promote
