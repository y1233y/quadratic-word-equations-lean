import Qwe.EightReady
import Qwe.EightTags
import Qwe.SevenShape

/-! Reinserting two pairs in a six-variable display. The first
reinsertion is internal to the second. The same tail survives both
insertions, even when a root neighbor is temporarily omitted. -/
namespace Qwe.Rauzy.EightPairs
open Diagram Select Seven Seven.Fuse Promote Parity
variable {F G H : Frame} {m n : Place} {s t : State} {e f : Pair}
  {k : Nat} {p : Nat → Point} {D E : Expansion} {l r : Tag}

theorem relocate (d : Displays F m s) (v : Valid s)
    (h : ∀ i ∈ names s.1, n i = m i) : Displays F n s := by
  have ini (u : Row) (a : names u ⊆ names s.1) : initial n F.root u = initial m F.root u := by
    cases u with
    | nil => rfl
    | cons x u => simp only [initial,entry,h _ (a List.mem_cons_self)]
  have rows (u : Row) (a : names u ⊆ names s.1) : gaps n F.root u = gaps m F.root u := by
    induction u with
    | nil => rfl
    | cons x u ih =>
      have sub : names u ⊆ names s.1 := fun i hi => a (List.mem_cons_of_mem _ hi)
      rw [gaps,gaps,ini u sub,ih sub,exit,h _ (a List.mem_cons_self)]
      rfl
  have a : names s.1 ⊆ names s.1 := List.Subset.refl _
  have b := v.2.symm.subset
  exact ⟨(ini _ a).trans (d.meet.trans (ini _ b).symm),
    (rows _ a) ▸ d.top,(rows _ b) ▸ d.bottom⟩

theorem pin_both (d : Displays H m t) (v : Valid t)
    (ns : names t.1 = [1,2,3,4,5,6]) (p : Nat → Point) (e f : Pair) :
    ∃ n, Displays H n t ∧ n 8 false = p e.1 ∧ n 8 true = p e.2 ∧
      n 7 false = p f.1 ∧ n 7 true = p f.2 := by
  let n : Place := fun i b => if i = 8 then p (if b then e.2 else e.1)
    else if i = 7 then p (if b then f.2 else f.1) else m i b
  refine ⟨n,relocate d v ?_,rfl,rfl,rfl,rfl⟩
  intro i hi
  rw [ns] at hi
  have a : i ≠ 8 := by rintro rfl; contradiction
  have b : i ≠ 7 := by rintro rfl; contradiction
  simp [n,a,b]

private theorem avoid_point (c : Coordinates F 8 k p) (reg : Regular F)
    (a : Admissible k e) {i : Nat} (lt : i < 16) (h : Avoid e i) :
    p e.1 ≠ p i ∧ p e.2 ≠ p i :=
  ⟨mt (c.inj reg (Nat.lt_trans a.2.1 a.2.2.1) lt).mp h.1,
    mt (c.inj reg a.2.2.1 lt).mp h.2⟩

theorem preserve_tail (c : Coordinates F 8 k p) (reg : Regular F) (rev : Reversible F)
    (lo : 2 ≤ k) (hi : k ≤ 8) (a : Admissible k e) (b : Admissible k f)
    (step : Step k e f) (x : Cut F (p e.1) (p e.2) 8 G D)
    (y : Cut G (p f.1) (p f.2) 7 H E) (d : Displays H m t) (v : Proper t)
    (clear : Clear t) (ns : names t.1 = [1,2,3,4,5,6])
    (d' : Displays G m (expandState E t)) :
    Proper (expandState E t) ∧ Proper (expandState D (expandState E t)) ∧
      Tail (expandState D (expandState E t)) := by
  have h₇ : 7 ∉ names t.1 := by rw [ns]; decide
  have h₈ : 8 ∉ names (expandState E t).1 := by
    rw [(y.occurrences d).1.mem_iff,ns]; decide
  have sub := c.after_one reg rev lo hi a x
  have zero : 0 ∈ remaining 8 e := by
    have z := a.1
    have u := a.2.1
    exact List.mem_filter.mpr ⟨List.mem_range.mpr (by decide),decide_eq_true ⟨by omega,by omega⟩⟩
  rcases step.1.2.2.2.2.1 with ⟨ha,hb⟩|⟨ha,hb⟩
  · have rt : Diagram.T F F.root = p 1 := by rw [←c.root,c.top _ (by decide)]; rfl
    have rt' : Diagram.T G G.root = p 1 := by
      rw [←sub.root,sub.top _ zero,bypass,show T 0 = 1 by rfl,
        ite_eq_right (Ne.symm ha.1),ite_eq_right (Ne.symm ha.2)]
    have ea := avoid_point c reg a (by decide : 1 < 16) ha
    have fb := avoid_point c reg b (by decide : 1 < 16) hb
    rw [←rt] at ea
    rw [←rt'] at fb
    obtain ⟨u,ut⟩ := y.clear_top d v h₇ (x.regular reg) clear.1 fb.1 fb.2
    obtain ⟨w,wt⟩ := x.clear_top d' u h₈ reg ut ea.1 ea.2
    exact ⟨u,w,.inl wt⟩
  · have rt : Diagram.B F F.root = p (2*k-1) := by rw [←c.root,c.bottom _ (by decide)]; rfl
    have rt' : Diagram.B G G.root = p (2*k-1) := by
      rw [←sub.root,sub.bottom _ zero,bypass,show B k 0 = 2*k-1 by rfl,
        ite_eq_right (Ne.symm ha.1),ite_eq_right (Ne.symm ha.2)]
    have ea := avoid_point c reg a (by omega : 2*k-1 < 16) ha
    have fb := avoid_point c reg b (by omega : 2*k-1 < 16) hb
    rw [←rt] at ea
    rw [←rt'] at fb
    obtain ⟨u,ut⟩ := y.clear_bottom d v h₇ (x.regular reg) clear.2 fb.1 fb.2
    obtain ⟨w,wt⟩ := x.clear_bottom d' u h₈ reg ut ea.1 ea.2
    exact ⟨u,w,.inr wt⟩

end Qwe.Rauzy.EightPairs
