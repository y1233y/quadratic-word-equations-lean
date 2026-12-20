import Qwe.Lift
import Qwe.PositiveBlocks

/-! Construct a projected state and an expansion table for an arbitrary
set of names containing the heads. Each retained occurrence receives its
own label. No sign restrictions are made here. -/
namespace Qwe.Rauzy
namespace Projection

def label (side : Bool) (i : Nat) := 2*i + if side then 1 else 0

theorem labels_distinct {a b : Bool} {i j : Nat} (h : label a i = label b j) :
    a = b ∧ i = j := by
  cases a <;> cases b <;> simp [label] at h ⊢ <;> omega

private def head (f : Nat → Row) (i : Nat) := (f i).headD ⟨0,false,[]⟩

private def contents (f : Nat → Row) (i : Nat) : Contents :=
  ⟨(head f i).gap,(f i).tail⟩

private def slot (b : Bool) (f : Nat → Row) (i : Nat) : Cell :=
  ⟨i,(head f i).sign,[(.con (label b i),false)]⟩

private def table (f g : Nat → Row) := Expansion.labels fun i =>
  if i % 2 = 0 then contents f (i / 2) else contents g (i / 2)

private theorem read_label (f g : Nat → Row) (i : Nat) (b : Bool) :
    (table f g).fill [(.con (label b i),false)] = contents (if b then g else f) i := by
  change (if label b i % 2 = 0 then contents f (label b i / 2)
    else contents g (label b i / 2)) = _
  have half : label b i / 2 = i := by cases b <;> simp [label] <;> omega
  rw [half]
  cases b with
  | false => exact ite_eq_left (by simp [label])
  | true => exact ite_eq_right (by simp [label])

private theorem expands (f g : Nat → Row) (b : Bool)
    {is : List Nat} {keep : Nat → Bool} {h : Nat → Row}
    (matchRow : (if b then g else f) = h) (ok : Plus.Table keep h is) :
    expandRow (table f g) (is.map (slot b h)) = is.flatMap h := by
  induction is with
  | nil => rfl
  | cons i is ih =>
    obtain ⟨_,x,p,e,nx,_⟩ := ok i (List.mem_cons_self ..)
    rw [List.map_cons,expandRow_cons,List.flatMap_cons,ih (fun j m => ok j (List.mem_cons_of_mem _ m))]
    have eq : (table f g).fill (slot b h i).gap = contents h i :=
      (read_label _ _ i b).trans (by rw [matchRow])
    rw [enlarge,eq]
    subst i
    simp [contents,head,slot,e]

private theorem names_slots (b : Bool) (f : Nat → Row) (is : List Nat) :
    names (is.map (slot b f)) = is := by simp [names,List.map_map,Function.comp_def,slot]

private theorem distinct_filter {s t : State} {keep : Nat → Bool} (diff : Distinct s)
    (ht : Plus.Ready keep s.1) (hb : Plus.Ready keep s.2)
    (et : names t.1 = (names s.1).filter keep)
    (eb : names t.2 = (names s.2).filter keep) : Distinct t := by
  obtain ⟨x,u,ex,px⟩ := ht
  obtain ⟨y,v,ey,py⟩ := hb
  obtain ⟨i,j,a,c,e,f,n⟩ := diff
  change names s.1 = _ at e
  change names s.2 = _ at f
  rw [ex] at e
  rw [ey] at f
  refine ⟨x.name,y.name,(names u).filter keep,(names v).filter keep,?_,?_,?_⟩
  · change names t.1 = _
    rw [et,ex,names,List.map_cons,List.filter_cons,ite_eq_left px]; rfl
  · change names t.2 = _
    rw [eb,ey,names,List.map_cons,List.filter_cons,ite_eq_left py]; rfl
  · exact fun h => n ((List.cons.inj e).1.symm.trans (h.trans (List.cons.inj f).1))


structure Model (keep : Nat → Bool) (s t : State) (d : Expansion) : Prop where
  exactRows : expandState d t = s
  valid : Valid t
  distinct : Distinct t
  left : names t.1 = (names s.1).filter keep
  right : names t.2 = (names s.2).filter keep
  topLabels : ∀ x ∈ t.1, x.gap = [(.con (label false x.name),false)]
  bottomLabels : ∀ x ∈ t.2, x.gap = [(.con (label true x.name),false)]

theorem project {s : State} (keep : Nat → Bool) (v : Valid s) (diff : Distinct s)
    (ht : Plus.Ready keep s.1) (hb : Plus.Ready keep s.2) :
    ∃ t d, Model keep s t d := by
  obtain ⟨f,ef,p⟩ := Plus.table_exists v.1 ht
  obtain ⟨g,eg,q⟩ := Plus.table_exists (v.2.nodup v.1) hb
  let a := (names s.1).filter keep
  let b := (names s.2).filter keep
  let t : State := (a.map (slot false f), b.map (slot true g))
  have left : names t.1 = (names s.1).filter keep := names_slots _ _ _
  have right : names t.2 = (names s.2).filter keep := names_slots _ _ _
  refine ⟨t,table f g,?_,?_,distinct_filter diff ht hb left right,left,right,?_,?_⟩
  · apply Prod.ext
    · exact (expands f g false rfl p).trans ef.symm
    · exact (expands f g true rfl q).trans eg.symm
  · unfold Valid
    rw [left,right]
    exact ⟨List.Pairwise.filter _ v.1,v.2.filter keep⟩
  · intro x m
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp m
    rfl
  · intro x m
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp m
    rfl

theorem Model.lift {keep : Nat → Bool} {s t u : State} {d : Expansion} {as : List Act}
    (m : Model keep s t d) (v : Valid s) (p : Path t as u) :
    ∃ bs, Path s bs (expandState d u) ∧ runs bs = runs as ∧
      as.length ≤ bs.length ∧ bs.length ≤ as.length * s.1.length := by
  have expanded := p.lift d (by rw [m.exactRows]; exact v)
  rw [m.exactRows] at expanded
  exact expanded

end Projection
end Qwe.Rauzy
