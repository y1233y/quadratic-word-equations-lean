import Qwe.FinitePrefix
import Qwe.Entry

/-! The signed evaluations used in the finite test agree with the
geometric witness on both rows. Changing a reference direction negates
the value assigned to that name and leaves occurrence values unchanged. -/
namespace Qwe.Rauzy

private def valueAtCell (f : Nat → Int) (x : Cell) : Int :=
  if x.sign then -f x.name else f x.name

private theorem values_row (f : Nat → Int) {u : Row} (nd : (names u).Nodup) :
    Negative.values f (strip u) = u.map (valueAtCell f) := by
  simp only [Negative.values,strip,names,List.map_map]
  apply List.map_congr_left
  intro x hx
  simp only [Function.comp_apply,Negative.score,signAt_mem nd hx,valueAtCell]

private theorem witness_iff (f : Nat → Int) {s : State} (v : Valid s) :
    Negative.Witness f (forget s) ↔
      Negative.SortedOne (s.1.map (valueAtCell f)) ∧
      Negative.SortedOne (s.2.map (valueAtCell f)) := by
  simp only [Negative.Witness,forget,values_row f v.1,values_row f (v.2.nodup v.1)]

namespace Finite

private theorem top_values (f : Nat → Int) (n : Nat) :
    ((Local.top n).map cell).map (valueAtCell f) =
      (List.range n).map (fun i => f i.succ) := by
  simp only [Local.top,Local.indices,List.map_map]
  apply List.map_congr_left
  intro i _
  simp only [Function.comp_apply,cell,valueAtCell,decide_eq_true_eq]
  have pos : ¬ Int.ofNat i.succ < 0 := Int.not_lt.mpr (Int.natCast_nonneg _)
  rw [ite_eq_right pos]
  rfl

private theorem bottom_values (f : Nat → Int) (p : Local.Row) :
    (p.map cell).map (valueAtCell f) = p.map (Entry.evaluate f) := by
  simp [valueAtCell,cell,Entry.evaluate,List.map_map,Function.comp_def]

theorem condition {p : Local.Row} (v : Valid (state p)) (nz : 0 < p.length)
    (h : Entry.ConditionA p) : conditionA (state p) := by
  obtain ⟨f,bound,firstTop,firstBottom,decreasing,bottom⟩ := h
  refine ⟨f,bound,(witness_iff f v).mpr ?_⟩
  simp only [state,pair]
  rw [top_values,bottom_values]
  refine ⟨⟨?_,?_⟩,⟨?_,bottom⟩⟩
  · cases p with
    | nil => contradiction
    | cons x u => simp [List.range_succ_eq_map,firstTop]
  · apply List.pairwise_map.mpr
    apply List.pairwise_lt_range.imp_of_mem
    intro i j _ hj lt
    have := List.mem_range.mp hj
    exact decreasing _ _ (by omega) (by omega) (by omega)
  · cases p with
    | nil => contradiction
    | cons x u => simpa using firstBottom

end Finite

private theorem repaint_values (f : Nat → Int) (q : Nat → Nat) (d : Nat → Bool) (u : Row) :
    ((u.map blankCell).map (paint q d)).map (valueAtCell f) =
      u.map (valueAtCell (Negative.score (f ∘ q) d)) := by
  simp only [List.map_map]
  apply List.map_congr_left
  intro x _
  simp only [Function.comp_apply,valueAtCell,Negative.score,paint,blankCell]
  have flip (b e : Bool) (z : Int) :
      (if (b != e) then -z else z) =
      (if b then -(if e then -z else z) else if e then -z else z) := by
    cases b <;> cases e <;> simp
  exact flip x.sign (d x.name) (f (q x.name))

theorem Bare.condition {s t : State} (e : Bare s t) (v : Valid s) (h : conditionA s) :
    conditionA t := by
  obtain ⟨f,bound,witness⟩ := h
  obtain ⟨q,d,_,_,ren⟩ := Equivalent.symm e
  refine ⟨Negative.score (f ∘ q) d,?_,(witness_iff _ (e.valid v)).mpr ?_⟩
  · intro i
    have hi := bound (q i)
    simp only [Negative.score,Function.comp_apply]
    split <;> omega
  · have read (u : Row) : (u.map blankCell).map (valueAtCell f) = u.map (valueAtCell f) := by
      rw [List.map_map]
      rfl
    have top := congrArg (fun r : State => r.1.map (valueAtCell f)) ren
    have bot := congrArg (fun r : State => r.2.map (valueAtCell f)) ren
    simp only [rename,blank,repaint_values,read] at top bot
    rw [top,bot]
    exact (witness_iff f v).mp witness

end Qwe.Rauzy
