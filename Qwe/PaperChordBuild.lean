import Qwe.PaperChordCycle
/-! Index the actual repeated visits of the expanded cycle.
No existence or dimension assumption about its chords is needed. -/
namespace Qwe.Rauzy.PaperChord
variable {l : List Nat} {a n i j : Nat} {w : Row}

private theorem once (nd : l.Nodup) (m : a ∈ l) : l.count a = 1 := by
  induction l with
  | nil => contradiction
  | cons b l ih =>
    obtain ⟨no,t⟩ := List.nodup_cons.mp nd
    rcases List.mem_cons.mp m with rfl|h
    · rw [List.count_cons_self,List.count_eq_zero_of_not_mem no]
    · have ne : b ≠ a := by rintro rfl; contradiction
      simp [ne,ih t h]

private theorem one_at (cnt : l.count a = 1) :
    ∃ i, ∀ k : Nat, l[k]? = some a ↔ k=i := by
  induction l with
  | nil => contradiction
  | cons x l ih =>
    by_cases e : x=a
    · subst x
      rw [List.count_cons_self] at cnt
      have miss : a ∉ l := List.count_eq_zero.mp (by omega)
      refine ⟨0,fun k => ?_⟩
      cases k with
      | zero => simp
      | succ k => simp [show l[k]? ≠ some a from fun h => miss (List.mem_of_getElem? h)]
    · obtain ⟨i,h⟩ := ih (by simpa [e] using cnt)
      refine ⟨i+1,fun k => ?_⟩
      cases k <;> simp [e,h]

private theorem two_at (cnt : l.count a = 2) :
    ∃ i j : Nat, i < j ∧ ∀ k : Nat, l[k]? = some a ↔ k=i ∨ k=j := by
  induction l with
  | nil => contradiction
  | cons x l ih =>
    by_cases e : x=a
    · subst x
      rw [List.count_cons_self] at cnt
      obtain ⟨i,h⟩ := one_at (l := l) (a := a) (by omega)
      refine ⟨0,i+1,by omega,fun k => ?_⟩
      cases k <;> simp [h]
    · obtain ⟨i,j,g,h⟩ := ih (by simpa [e] using cnt)
      refine ⟨i+1,j+1,by omega,fun k => ?_⟩
      cases k <;> simp [e,h]

private theorem at_hit (h : (names w)[i]? = some a) :
    ∃ x, w[i]? = some x ∧ x.name = a := by
  rw [names,List.getElem?_map] at h
  cases e : w[i]? with
  | none => simp [e] at h
  | some x => exact ⟨x,rfl,by simpa [e] using h⟩

theorem at_name {x : Cell} (h : w[i]? = some x) : (names w)[i]? = some x.name := by
  simp [names,h]

theorem indexed (nd : l.Nodup) (perm : (names w).Perm (l ++ l)) :
    ∃ D : Chords.Diagram l.length, Chart D l.get w := by
  classical
  have occ (e : Fin l.length) :
      ∃ i j : Nat, i < j ∧ ∀ k : Nat, (names w)[k]? = some (l.get e) ↔ k=i ∨ k=j := by
    apply two_at
    rw [perm.count_eq,List.count_append,once nd (l.get_mem e)]
  let lo (e : Fin l.length) := Classical.choose (occ e)
  let hi (e : Fin l.length) := Classical.choose (Classical.choose_spec (occ e))
  have pair (e : Fin l.length) : lo e < hi e ∧
      ∀ k : Nat, (names w)[k]? = some (l.get e) ↔ k=lo e ∨ k=hi e :=
    Classical.choose_spec (Classical.choose_spec (occ e))
  have inj (e f : Fin l.length) (eq : l.get e = l.get f) : e=f :=
    Fin.ext (nd.getElem_inj.mp eq)
  let sign (i : Nat) := (w[i]?).any Cell.sign
  let D : Chords.Diagram l.length :=
    ⟨lo,hi,fun e => sign (lo e) == sign (hi e),fun e => (pair e).1,
      fun e f ne k u v => ne (inj e f (Option.some.inj
        (((pair e).2 k).mpr u |>.symm.trans (((pair f).2 k).mpr v))))⟩
  refine ⟨D,inj,?_,?_⟩
  · intro e
    obtain ⟨x,hx,ex⟩ := at_hit (((pair e).2 _).mpr (.inl rfl))
    obtain ⟨y,hy,ey⟩ := at_hit (((pair e).2 _).mpr (.inr rfl))
    exact ⟨_,_,hx,hy,ex,ey,by simp [D,sign,hx,hy]⟩
  · intro i x get
    have h := at_name get
    have mem := perm.mem_iff.mp (List.mem_of_getElem? h)
    rw [List.mem_append,or_self] at mem
    obtain ⟨e,eq⟩ := List.mem_iff_get.mp mem
    exact ⟨e,((pair e).2 i).mp (by rw [eq]; exact h)⟩

namespace Board
variable (X : Board)
theorem index (v : Valid X.state) :
    ∃ D : Chords.Diagram X.extra.length, Chart D X.extra.get X.word :=
  indexed (X.partition v).2.1 (X.twice v)

theorem circuit_nullity (v : Proper X.state) :
    ∃ D : Chords.Diagram X.extra.length, Chart D X.extra.get X.word ∧
    ∃ d, Chords.Exactly D.Kernel (2^d) ∧ d ≤ X.extra.length ∧
      Marked.cycles X.state = d+1 ∧ (X.extra.length-d) + 3 = Marked.mu X.state := by
  obtain ⟨D,chart⟩ := X.index v.1
  exact ⟨D,chart,X.rank v chart rfl⟩
end Board
end Qwe.Rauzy.PaperChord
