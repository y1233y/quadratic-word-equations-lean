import Qwe.SevenFusePair
import Qwe.SevenRestore

/-! The spliced frame still locates the deleted pair after moving to a
different representative. Reinserting the pair and projecting to the
retained names recovers that representative up to its gap labels. -/
namespace Qwe.Rauzy.Seven.Fuse
open Diagram Promote

variable {F G : Frame} {D : Expansion} {x y : Point} {i : Nat}
  {m : Place} {t : State}

private def inserted (D : Expansion) (u : Row) : List Nat :=
  u.flatMap (fun c => names (D.fill c.gap).hidden)

private theorem split_names (D : Expansion) (u : Row) :
    (names (expandRow D u)).Perm (names u ++ inserted D u) := by
  induction u with
  | nil => exact .nil
  | cons c u ih =>
    rw [expandRow_cons]
    simp only [names,enlarge,List.map_append,List.map_cons,List.cons_append,
      inserted,List.flatMap_cons]
    exact .cons _ ((List.Perm.append_left _ ih).trans (List.perm_append_comm_assoc ..))

private theorem inserted_hit {u : Row} {a b z : Point} {g : Signed.Row}
    (h : (a,b,g) ∈ gaps m z u) (mem : i ∈ names (D.fill g).hidden) :
    i ∈ inserted D u := by
  induction u with
  | nil => contradiction
  | cons c u ih =>
    rw [gaps,List.mem_append] at h
    change i ∈ names (D.fill c.gap).hidden ++ inserted D u
    rcases h with h|h
    · apply List.mem_append_left
      rcases List.mem_cons.mp h with e|e
      · rw [(Prod.mk.inj (Prod.mk.inj e).2).2] at mem
        exact mem
      · have eq := (Prod.mk.inj (Prod.mk.inj (List.mem_singleton.mp e)).2).2
        simpa only [eq,D.reverse,Contents.names_rev,List.mem_reverse] using mem
    · exact List.mem_append_right _ (ih h)

private theorem Cut.hit (p : Cut F x y i G D) (d : Displays G m t) :
    i ∈ inserted D t.1 := by
  obtain ⟨a,b,c,e,g,h,j,k,u,v,_,_,rfl,rfl⟩ := p.spec
  apply inserted_hit (d.top.mem_iff.mpr (show (a,b,slot false false) ∈
    cutEdges false a b u from List.mem_cons_self))
  rw [table_slot]
  exact List.mem_cons_self

private theorem Cut.only (p : Cut F x y i G D) {u : Row} {n : Nat}
    (h : n ∈ inserted D u) : n = i := by
  classical
  obtain ⟨a,b,c,e,g,k,j,l,r,s,_,_,_,rfl⟩ := p.spec
  obtain ⟨z,_,hz⟩ := List.mem_flatMap.mp h
  by_cases f : fresh z.gap
  · obtain ⟨side,sign,eq⟩ := f
    rw [eq,table_slot] at hz
    cases side <;> cases sign <;> exact List.mem_singleton.mp hz
  · simp [table,f,names] at hz

/-- There is at least one hidden occurrence in the top row, from the
new edge. Its name is the only one the expansion can insert, so validity
of the expanded row forces exactly one occurrence. -/
theorem Cut.support (p : Cut F x y i G D) (d : Displays G m t)
    (w : Valid (expandState D t)) :
    (names (expandState D t).1).Perm (i :: names t.1) := by
  have perm := (split_names D t.1).trans List.perm_append_comm
  have nd := (List.nodup_append.mp (perm.nodup w.1)).1
  have hit := p.hit d
  have only := @Cut.only F G D x y i p t.1
  have eq : inserted D t.1 = [i] := by
    cases e : inserted D t.1 with
    | nil => rw [e] at hit; contradiction
    | cons z u =>
      have hz := only (n := z) (e.symm ▸ List.mem_cons_self)
      subst z
      rw [e] at nd
      cases u with
      | nil => rfl
      | cons j u =>
        have hj := only (n := j) (e.symm ▸ List.mem_cons_of_mem _ List.mem_cons_self)
        exact False.elim ((List.nodup_cons.mp nd).1 (List.mem_cons.mpr (.inl hj.symm)))
  rw [eq] at perm
  exact perm

private theorem distinct_expand (v : Distinct t) (D : Expansion) : Distinct (expandState D t) := by
  obtain ⟨x,y,u,w,hx,hy,ne⟩ := v
  have head {r : Row} {j : Nat} {l : List Nat} (e : names r = j::l) :
      ∃ q, names (expandRow D r) = j::q := by
    cases r with
    | nil => contradiction
    | cons c r =>
      rw [←(List.cons.inj e).1]
      exact ⟨_,rfl⟩
  obtain ⟨a,e⟩ := head (r := t.1) hx
  obtain ⟨b,f⟩ := head (r := t.2) hy
  exact ⟨x,y,a,b,e,f,ne⟩

theorem Cut.recut_of_valid (p : Cut F x y i G D) (d : Displays G m t)
    (v : Proper t) (bt : ClearBase t) (w : Valid (expandState D t)) :
    Cuttable (expandState D t) i := by
  let keep := fun i => decide (i ∈ names t.1)
  have ready {u : Row} {j : Nat} {a : List Nat}
      (e : names u = j::a) (sub : names u ⊆ names t.1) :
      Plus.Ready keep (expandRow D u) := by
    cases u with
    | nil => contradiction
    | cons c u =>
      exact ⟨_,_,rfl,decide_eq_true (sub List.mem_cons_self)⟩
  obtain ⟨x,y,u,z,hx,hy,_⟩ := v.2.1
  have ht := ready (u := t.1) hx (List.Subset.refl _)
  have hb := ready (u := t.2) hy v.1.2.symm.subset
  obtain ⟨r,E,a⟩ := Projection.project keep w (distinct_expand v.2.1 D) ht hb
  obtain ⟨vr,br⟩ := ClearBase.of_blank
    ((blank_retain D v.1 w).symm.trans a.blank_restrict) v bt
  have eq : names r.1 = names t.1 := a.left.trans (Lift.retain_filter w.1 .rfl)
  exact ⟨r,⟨keep,E,ht,hb,a⟩,vr,br,by rw [eq]; exact p.support d w⟩

theorem Cut.recut (p : Cut F x y i G D) (d : Displays G m t) (v : Proper t)
    (bt : ClearBase t) (_h : i ∉ names t.1) (_reg : Regular F)
    (w : Proper (expandState D t)) : Cuttable (expandState D t) i :=
  p.recut_of_valid d v bt w.1

theorem Cut.recut_clear (p : Cut F x y i G D) (d : Displays G m t) (v : Proper t)
    (bt : ClearBase t) (h : i ∉ names t.1) (reg : Regular F)
    (w : Proper (expandState D t)) (c : Promote.Clear (expandState D t)) :
    Cuttable (expandState D t) i ∧ ClearBase (expandState D t) := by
  obtain ⟨u,a,q⟩ := bt.base
  obtain ⟨r,b,k,_⟩ := recover_Q w c q ((a.embedding v q.1).trans (Emb.expand v w.1))
  exact ⟨p.recut d v bt h reg w,c,r,b,k⟩

end Qwe.Rauzy.Seven.Fuse
