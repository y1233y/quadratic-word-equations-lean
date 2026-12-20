import Qwe.SevenStrip
import Qwe.SevenRestore
import Qwe.SevenUnique
import Qwe.SevenUnfuse

/-! §9. Lift a local change of representative while retaining the
seven selected names. The old hidden pairs keep their placements.
Only the names present in the reduced diagram take their placements
from the new representative. -/
namespace Qwe.Rauzy.Seven
open Diagram Parity Promote
variable {s t w : State} {l r : Tag} {K : Nat} {D : Expansion}
  {F G : Frame} {m n o : Place}

/-- Recover the selected names in the expansion. The hidden names are
exactly those already hidden plus the ones inserted by the expansion. -/
theorem raise_Q (v : Proper t) (p : Marked.Projects t w) (q : Marked.Q w)
    (u : Proper (expandState D t)) (c : Promote.Clear (expandState D t)) :
    ∃ z, Marked.Projects (expandState D t) z ∧ Marked.Q z ∧
      (names z.1).Perm (names w.1) ∧
      ∀ i, Hidden (expandState D t) z i ↔ Hidden t w i ∨ Hidden (expandState D t) t i := by
  have a := p.embedding v q.1
  have b := Emb.expand v u.1
  obtain ⟨z,j,k,perm⟩ := recover_Q u c q (a.trans b)
  refine ⟨z,j,k,perm,fun i => ⟨?_,?_⟩⟩
  · intro h
    by_cases mem : i ∈ names t.1
    · exact .inl ⟨mem,fun hit => h.2 (perm.mem_iff.mpr hit)⟩
    · exact .inr ⟨h.1,mem⟩
  · rintro (h|h)
    · exact ⟨b.mem h.1,fun hit => h.2 (perm.mem_iff.mp hit)⟩
    · exact ⟨h.1,fun hit => h.2 (a.mem (perm.mem_iff.mp hit))⟩

theorem lift_cleared (c : PairOn l r s t) (ns : (names s.1).Perm (names t.1))
    (a : Cost K s t) (b : Cost K t s) (D : Expansion)
    (v : Proper (expandState D s)) (cl : Promote.Clear (expandState D s)) (ct : ClearBase t) :
    Proper (expandState D t) ∧ ClearBase (expandState D t) ∧
    Cost K (expandState D s) (expandState D t) ∧ Cost K (expandState D t) (expandState D s) := by
  obtain ⟨u,h⟩ := (c.reduction_any D ns).clear v.1 ct.clear cl
  obtain ⟨w,p,q⟩ := ct.base
  obtain ⟨z,j,k,_⟩ := raise_Q c.second p q u h
  exact ⟨u,⟨h,z,j,k⟩,a.expand c.first.1 v.1 u.1,b.expand c.second.1 u.1 v.1⟩

def raiseFrame (D : Expansion) (m : Place) (F : Frame) : Frame :=
  ⟨F.root,F.top.flatMap (Fuse.splitArc m D),F.bottom.flatMap (Fuse.splitArc m D)⟩

theorem raise_display (D : Expansion) (d : Displays F m t) :
    Displays (raiseFrame D m F) m (expandState D t) := by
  constructor
  · simp only [raiseFrame,expandState,Fuse.expand_initial]
    exact d.meet
  · exact (Fuse.expand_gaps m D F.root t.1).trans (d.top.flatMap_right _)
  · exact (Fuse.expand_gaps m D F.root t.2).trans (d.bottom.flatMap_right _)

private theorem agree_row {u : Row} {z : Point} (h : ∀ i ∈ names u, o i = n i) :
    initial o z u = initial n z u ∧ gaps o z u = gaps n z u := by
  induction u with
  | nil => exact ⟨rfl,rfl⟩
  | cons x u ih =>
    have ex := h _ List.mem_cons_self
    obtain ⟨a,b⟩ := ih (fun i hi => h i (List.mem_cons_of_mem _ hi))
    rw [gaps,gaps,a,b]
    simp [initial,entry,exit,ex]

private theorem agree_forward {a b : Point} {g : Signed.Row} {u : Row}
    (h : ∀ i ∈ names u, o i = m i) :
    Fuse.forward o a b g u = Fuse.forward m a b g u := by
  induction u generalizing a g with
  | nil => rfl
  | cons x u ih =>
    have ex := h _ List.mem_cons_self
    rw [Fuse.forward,Fuse.forward,ih (fun i hi => h i (List.mem_cons_of_mem _ hi))]
    simp only [entry,exit,ex]

private theorem extras (D : Expansion) (u : Row) :
    (names (expandRow D u)).Perm
      (names u ++ u.flatMap (fun x => names (D.fill x.gap).hidden)) := by
  induction u with
  | nil => exact .nil
  | cons x u ih =>
    rw [expandRow_cons]
    simp only [names,enlarge,List.map_append,List.map_cons,List.cons_append,List.flatMap_cons]
    exact .cons _ ((List.Perm.append_left _ ih).trans (List.perm_append_comm_assoc ..))

private theorem in_extra {z : Point} {u : Row} {e : Arc} {i : Nat}
    (he : e ∈ gaps n z u) (hi : i ∈ names (D.fill e.2.2).hidden) :
    i ∈ u.flatMap (fun x => names (D.fill x.gap).hidden) := by
  induction u with
  | nil => contradiction
  | cons x u ih =>
    rw [List.flatMap_cons]
    rcases List.mem_append.mp he with h|h
    · apply List.mem_append_left
      rcases List.mem_cons.mp h with rfl|h
      · exact hi
      · obtain rfl := List.mem_singleton.mp h
        simpa only [D.reverse,Contents.names_rev,List.mem_reverse] using hi
    · exact List.mem_append_right _ (ih h)

private theorem agree_edges {z : Point} {u : Row} {E : List Arc}
    (p : (gaps n z u).Perm E) (nd : (names (expandRow D u)).Nodup)
    (outside : ∀ i, i ∉ names u → o i = m i) :
    E.flatMap (Fuse.splitArc o D) = E.flatMap (Fuse.splitArc m D) := by
  rw [List.flatMap_def,List.flatMap_def]
  apply congrArg List.flatten
  apply List.map_congr_left
  intro e he
  apply agree_forward
  intro i hi
  have mem := in_extra (p.mem_iff.mpr he) hi
  exact outside i (fun h => (List.nodup_append.mp ((extras D u).nodup nd)).2.2 _ h _ mem rfl)

theorem raise_display_mixed (D : Expansion) (dt : Displays F n t)
    (v : Valid t) (w : Valid (expandState D t))
    (inside : ∀ i ∈ names t.1, o i = n i) (outside : ∀ i, i ∉ names t.1 → o i = m i) :
    Displays (raiseFrame D m F) o (expandState D t) := by
  have a : Displays F o t := by
    obtain ⟨ht,gt⟩ := agree_row (z := F.root) inside
    obtain ⟨hb,gb⟩ := agree_row (z := F.root) (u := t.2)
      (fun i hi => inside i (v.2.mem_iff.mpr hi))
    exact ⟨ht.trans (dt.meet.trans hb.symm),gt.symm ▸ dt.top,gb.symm ▸ dt.bottom⟩
  have es := agree_edges dt.top w.1 outside
  have et := agree_edges dt.bottom (w.2.nodup w.1)
    (fun i hi => outside i (fun h => hi (v.2.mem_iff.mp h)))
  have eq : raiseFrame D o F = raiseFrame D m F := by rw [raiseFrame,raiseFrame,es,et]
  rw [←eq]
  exact raise_display D a

/-- Lift a new display to the original labelled frame. The new placement
agrees with the local display on the retained names and with the original
placement on every name absent from that display. -/
theorem raise_pair (ds : Displays F m s) (dt : Displays F n t)
    (big : Displays G m (expandState D s)) (v : Valid t) (w : Valid (expandState D t))
    (root : G.root = F.root) :
    ∃ o, Displays G o (expandState D t) ∧ (∀ i ∈ names t.1, o i = n i) ∧
      (∀ i, i ∉ names t.1 → o i = m i) := by
  let o : Place := fun i => if i ∈ names t.1 then n i else m i
  have inside : ∀ i ∈ names t.1, o i = n i := fun _ h => ite_eq_left h
  have outside : ∀ i, i ∉ names t.1 → o i = m i := fun _ h => ite_eq_right h
  have a := raise_display D ds
  have b := raise_display_mixed D dt v w inside outside
  obtain ⟨_,top,bot⟩ := big
  have e : G.root = (raiseFrame D m F).root := root
  rw [e] at top bot
  refine ⟨o,⟨?_,?_,?_⟩,inside,outside⟩
  · rw [e]; exact b.meet
  · rw [e]; exact b.top.trans (a.top.symm.trans top)
  · rw [e]; exact b.bottom.trans (a.bottom.symm.trans bot)

/-- All hidden pairs from outside the reduced state survive undisturbed.
The remaining hidden pairs are exactly the ones chosen locally. -/
theorem raise_hides (v : Proper t) (p : Marked.Projects t w) (q : Marked.Q w)
    (u : Proper (expandState D t)) (c : Promote.Clear (expandState D t))
    (inside : ∀ i ∈ names t.1, o i = n i) (outside : ∀ i, i ∉ names t.1 → o i = m i) :
    ∃ z, Marked.Projects (expandState D t) z ∧ Marked.Q z ∧
      ∀ x y, Hides (expandState D t) z o x y ↔
        Hides t w n x y ∨ Hides (expandState D t) t m x y := by
  obtain ⟨z,j,k,_,h⟩ := raise_Q v p q u c
  refine ⟨z,j,k,fun x y => ⟨?_,?_⟩⟩
  · rintro ⟨i,b,hi,rfl,rfl⟩
    rcases (h i).mp hi with a|a
    · rw [inside i a.1]; exact .inl ⟨i,b,a,rfl,rfl⟩
    · rw [outside i a.2]; exact .inr ⟨i,b,a,rfl,rfl⟩
  · rintro (⟨i,b,hi,rfl,rfl⟩|⟨i,b,hi,rfl,rfl⟩)
    · exact ⟨i,b,(h i).mpr (.inl hi),by rw [inside i hi.1],by rw [inside i hi.1]⟩
    · exact ⟨i,b,(h i).mpr (.inr hi),by rw [outside i hi.2],by rw [outside i hi.2]⟩


theorem Reduction.raise_hides (red : Reduction D l r s t)
    (p : Marked.Projects t w) (q : Marked.Q w)
    (u : Proper (expandState D t)) (c : Promote.Clear (expandState D t))
    (inside : ∀ i ∈ names t.1, o i = n i) (outside : ∀ i, i ∉ names t.1 → o i = m i) :
    ∃ z, Marked.Projects (expandState D t) z ∧ Marked.Q z ∧
      ∀ x y, Hides (expandState D t) z o x y ↔
        Hides t w n x y ∨ Hides (expandState D s) s m x y := by
  obtain ⟨z,j,k,eq⟩ := Seven.raise_hides red.pair.second p q u c inside outside
  refine ⟨z,j,k,fun x y => (eq x y).trans (or_congr Iff.rfl ?_)⟩
  simp only [Hides,Hidden,red.names_perm.mem_iff,red.common.names_perm.mem_iff]

end Qwe.Rauzy.Seven
