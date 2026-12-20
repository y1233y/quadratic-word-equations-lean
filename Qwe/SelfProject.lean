import Qwe.Marked

/-! Identity projection and examples for the marked configurations. -/
namespace Qwe.Rauzy.Marked
variable {s t : State} {d : Expansion}

private theorem same_row (l : Row) (d : Expansion)
    (h : names l = names (expandRow d l)) :
    (expandRow d l).map blankCell = l.map blankCell := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    have le : l.length ≤ (expandRow d l).length := by
      have aux (w : Row) : w.length ≤ (expandRow d w).length := by
        induction w with
        | nil => exact Nat.zero_le _
        | cons b w hi =>
          simp [enlarge]
          omega
      exact aux l
    have len := congrArg List.length h
    simp [names,enlarge] at len
    have zero : (d.fill a.gap).hidden = [] := List.eq_nil_of_length_eq_zero (by omega)
    simp only [expandRow_cons,enlarge,zero,List.cons_append,List.nil_append] at h ⊢
    simp only [List.map_cons,ih (List.cons.inj h).2]
    rfl

theorem self_projection (v : Valid s) (ds : Distinct s) :
    ∃ t, Projects s t ∧ t.1.length = s.1.length ∧ blank t = blank s := by
  have ready (r : Row) (h : r ≠ []) : Plus.Ready (fun _ => true) r := by
    cases r with
    | nil => contradiction
    | cons c r => exact ⟨_,_,rfl,rfl⟩
  have keep := ds
  obtain ⟨x,y,u,w,hx,hy,_⟩ := ds
  change names s.1 = _ at hx
  change names s.2 = _ at hy
  have ht := ready s.1 (fun h => by rw [h] at hx; cases hx)
  have hb := ready s.2 (fun h => by rw [h] at hy; cases hy)
  obtain ⟨t,d,model⟩ := Projection.project _ v keep ht hb
  have tr (l : List Nat) : l.filter (fun _ => true) = l := by
    induction l with
    | nil => rfl
    | cons _ _ ih => simp [ih]
  refine ⟨t,⟨_,_,ht,hb,model⟩,?_,?_⟩
  · simpa [names,tr] using congrArg List.length model.left
  · have h := model.left
    have g := model.right
    rw [←model.exactRows] at h g ⊢
    simp only [tr] at h g
    exact (Prod.ext (same_row _ _ h) (same_row _ _ g)).symm

theorem visit_self {k : Nat} {pred : State → Prop}
    (v : Valid s) (d : Distinct s) (le : s.1.length = k)
    (h : ∀ u, blank u = blank s → pred u) : visit k pred s := by
  obtain ⟨u,a,b,c⟩ := self_projection v d
  exact ⟨u,u,u,[],[],a,b.trans le,.nil _,h u c,.nil _,Equivalent.refl _⟩

theorem P_proper : Proper P := by
  refine ⟨⟨by decide,by decide⟩,⟨0,3,[1,2,3],[1,2,0],rfl,rfl,by decide⟩,?_⟩
  intro k hk le
  change k < 4 at le
  have : k = 1 ∨ k = 2 ∨ k = 3 := by omega
  rcases this with rfl|rfl|rfl <;> decide

theorem P_marked : four P := by
  apply visit_self P_proper.1 P_proper.2.1 rfl
  intro u eq
  exact show Equivalent (blank P) (blank u) by rw [eq]; exact .refl _

end Qwe.Rauzy.Marked
