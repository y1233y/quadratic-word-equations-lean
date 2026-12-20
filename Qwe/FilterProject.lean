import Qwe.Marked

/-! A visible subpair retains both heads and forgets all gap words.
An expansion inserts extra cells but does not change the signs of retained
cells. Filtering back to their names therefore commutes with forgetting gaps. -/
namespace Qwe.Rauzy

def restrictTo (keep : Nat → Bool) (s : State) : State :=
  (s.1.filter (fun x => keep x.name),s.2.filter (fun x => keep x.name))

def VisibleP (s : State) : Prop :=
  ∃ keep, Plus.Ready keep s.1 ∧ Plus.Ready keep s.2 ∧ Bare Marked.P (restrictTo keep s)

variable {s t : State} {d : Expansion} {keep : Nat → Bool}

theorem restrictTo_comp (k l : Nat → Bool) (s : State) :
    restrictTo k (restrictTo l s) = restrictTo (fun i => k i && l i) s := by
  simp [restrictTo]

theorem blank_restrictTo (k : Nat → Bool) (s : State) :
    blank (restrictTo k s) = restrictTo k (blank s) := by
  simp [blank,restrictTo,List.filter_map,Function.comp_def,blankCell]

private theorem blank_sublist (d : Expansion) (u : Row) :
    (u.map blankCell).Sublist ((expandRow d u).map blankCell) := by
  induction u with
  | nil => exact .refl _
  | cons x u ih =>
    rw [expandRow_cons,List.map_append,enlarge,List.map_cons,List.map_cons,List.cons_append]
    exact .cons_cons _ (ih.trans (List.sublist_append_right _ _))

private theorem blank_filter {u : Row}
    (e : names u = (names (expandRow d u)).filter keep) :
    ((expandRow d u).filter (fun x => keep x.name)).map blankCell = u.map blankCell := by
  have retained : (u.map blankCell).filter (fun x => keep x.name) = u.map blankCell := by
    apply List.filter_eq_self.mpr
    intro x hx
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
    have hy' : y.name ∈ names u := List.mem_map_of_mem hy
    rw [e] at hy'
    exact (List.mem_filter.mp hy').2
  have sub := (blank_sublist d u).filter (fun x => keep x.name)
  rw [retained,List.filter_map] at sub
  apply (sub.eq_of_length_le _).symm
  have h := congrArg List.length e
  simpa [names,List.filter_map,Function.comp_def,blankCell] using Nat.le_of_eq h.symm

theorem Projection.Model.blank_restrict (p : Projection.Model keep s t d) :
    blank (restrictTo keep s) = blank t := by
  obtain ⟨rfl,_,_,ht,hb,_,_⟩ := p
  exact Prod.ext (blank_filter (d := d) ht) (blank_filter (d := d) hb)

theorem VisibleP.projects (h : VisibleP s) (v : Valid s) (diff : Distinct s) :
    Marked.projectsP s := by
  obtain ⟨k,ht,hb,q⟩ := h
  obtain ⟨t,d,p⟩ := Projection.project k v diff ht hb
  refine ⟨t,⟨k,d,ht,hb,p⟩,?_⟩
  unfold Bare at q ⊢
  rwa [p.blank_restrict] at q

theorem VisibleP.four (h : VisibleP s) (v : Valid s) (d : Distinct s) : Marked.four s := by
  obtain ⟨t,p,q⟩ := h.projects v d
  refine ⟨t,t,t,[],[],p,?_,.nil _,q,.nil _,Equivalent.refl _⟩
  obtain ⟨f,e,_,_,eq⟩ := q
  have len := congrArg (fun r : State => r.1.length) eq
  simpa [rename,blank,Marked.P] using len.symm

theorem blank_retain (d : Expansion) (v : Valid s) (big : Valid (expandState d s)) :
    blank (restrictTo (fun i => decide (i ∈ names s.1)) (expandState d s)) = blank s :=
  Prod.ext (blank_filter (d := d) (Lift.retain_filter big.1 .rfl).symm)
    (blank_filter (d := d) (Lift.retain_filter (big.2.nodup big.1) v.2.symm).symm)

theorem VisibleP.expand (h : VisibleP s) (v : Valid s)
    (big : Valid (expandState d s)) : VisibleP (expandState d s) := by
  obtain ⟨k,ht,hb,q⟩ := h
  let old := fun i => decide (i ∈ names s.1)
  let selected := fun i => k i && old i
  have ready (u : Row) (sub : names u ⊆ names s.1) (rd : Plus.Ready k u) :
      Plus.Ready selected (expandRow d u) := by
    obtain ⟨x,w,rfl,hx⟩ := rd
    have mem : x.name ∈ names s.1 := sub List.mem_cons_self
    exact ⟨_,_,rfl,by simp [selected,old,hx,mem]⟩
  refine ⟨selected,ready _ (List.Subset.refl _) ht,ready _ v.2.symm.subset hb,?_⟩
  unfold Bare at q ⊢
  rw [← restrictTo_comp k old,blank_restrictTo,show blank (restrictTo old (expandState d s)) =
    blank s from blank_retain d v big,← blank_restrictTo]
  exact q

end Qwe.Rauzy
