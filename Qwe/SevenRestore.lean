import Qwe.SevenReads

/-! Consequences of a common deletion for the other end of a lift.
We retain the name set, the gap indices and the two root gaps, even
when no path between the reduced endpoints has yet been constructed. -/
namespace Qwe.Rauzy.Seven
open Parity Diagram Promote Select
variable {d : Expansion} {s t : State} {l r a b : Tag} {u v : Row}
    {F : Nat → Contents}

/-- The names from a lifted row are the names already present and the
names inserted into the gaps, up to permutation. -/
private theorem material (h : Reads d l F u) :
    (names (expandRow d u)).Perm (names u ++ (tags l u).flatMap (fun i => names (F i).hidden)) := by
  induction u with
  | nil => exact .nil
  | cons x u ih =>
    have p : (names (d.fill x.gap).hidden).Perm (names (F (l x.gap)).hidden) := by
      rcases h x List.mem_cons_self with e|e
      · rw [e]
      · rw [e,Contents.names_rev]
        exact List.reverse_perm _
    have rest := ih (fun y m => h y (List.mem_cons_of_mem _ m))
    rw [expandRow_cons]
    simp only [names,tags,List.map_append,enlarge,List.map_cons,List.cons_append,
      List.flatMap_cons]
    exact .cons _ ((p.append rest).trans (List.perm_append_comm_assoc ..))

private theorem name_row (h : Reads d l F u) (g : Reads d l F v)
    (p : (names u).Perm (names v)) (a : (tags l u).Perm (tags l v)) :
    (names (expandRow d u)).Perm (names (expandRow d v)) :=
  (material h).trans ((p.append (a.flatMap_right _)).trans (material g).symm)

theorem Reduction.names_perm (red : Reduction d l r s t) :
    (names (expandState d s).1).Perm (names (expandState d t).1) := by
  obtain ⟨_,h,g⟩ := red.common.top
  exact name_row h g red.common.names_perm red.common.labels.top

theorem Reduction.valid (red : Reduction d l r s t) (v : Valid (expandState d s)) :
    Valid (expandState d t) := by
  obtain ⟨_,h,g⟩ := red.common.bottom
  have bot := red.pair.first.1.2.symm.trans (red.common.names_perm.trans red.pair.second.1.2)
  exact ⟨red.names_perm.nodup v.1,
    red.names_perm.symm.trans (v.2.trans (name_row h g bot red.common.labels.bottom))⟩

private def labels (a : Tag) (c : Contents) := a c.first :: tags a c.hidden

private theorem labels_rev (ha : Parity.Stable a) (c : Contents) :
    labels a c.rev = (labels a c).reverse := by
  obtain ⟨g,r⟩ := c
  induction r generalizing g with
  | nil => simp [labels,Contents.rev,Contents.invert,tags,ha g]
  | cons x r ih =>
    have tail := ih x.gap
    simp only [labels,Contents.rev,Contents.invert,tags,List.map_append,List.reverse_cons,
      List.map_cons] at tail ⊢
    rw [←List.cons_append,tail]
    simp [ha g]

private theorem indices (h : Reads d l F u) (ha : Parity.Stable a) :
    (tags a (expandRow d u)).Perm ((tags l u).flatMap (fun i => labels a (F i))) := by
  induction u with
  | nil => exact .nil
  | cons x u ih =>
    have p : (labels a (d.fill x.gap)).Perm (labels a (F (l x.gap))) := by
      rcases h x List.mem_cons_self with e|e
      · rw [e]
      · rw [e,labels_rev ha]
        exact List.reverse_perm _
    have rest := ih (fun y m => h y (List.mem_cons_of_mem _ m))
    rw [expandRow_cons]
    simp only [tags,List.map_append,List.map_cons,List.flatMap_cons]
    exact p.append rest

private theorem label_row (h : Reads d l F u) (g : Reads d l F v)
    (ha : Parity.Stable a) (p : (tags l u).Perm (tags l v)) :
    (tags a (expandRow d u)).Perm (tags a (expandRow d v)) :=
  (indices h ha).trans ((p.flatMap_right _).trans (indices g ha).symm)

theorem Reduction.transport (red : Reduction d l r s t)
    (ha : Parity.Stable a) (hb : Parity.Stable b) :
    Parity.Transport a b (expandState d s) (expandState d t) := by
  obtain ⟨_,h,g⟩ := red.common.top
  obtain ⟨_,p,q⟩ := red.common.bottom
  exact ⟨label_row h g ha red.common.labels.top,label_row p q hb red.common.labels.bottom⟩

theorem Reduction.unique (red : Reduction d l r s t) (ha : Parity.Stable a) (hb : Parity.Stable b)
    (h : Parity.Unique a b (expandState d s)) : Parity.Unique a b (expandState d t) :=
  ⟨(red.transport ha hb).top.nodup h.1,(red.transport ha hb).bottom.nodup h.2⟩


private theorem root_label {E : Frame} {m : Place} {x : Cell}
    (f : Regular E) (a : Displays E m s) (i : Bool) (hs : side s i = u ++ [x]) :
    Diagram.label (E.row i) E.root = Signed.bar x.gap := by
  apply get_label (y := exit m x) (f.row_nodup i)
  apply (a.row i).mem_iff.mp
  rw [hs,gaps_append]
  exact List.mem_append_right _ (List.mem_cons_of_mem _ List.mem_cons_self)

/-- The final gap is read from the arc departing from the common root,
so even the orientation of the gap agrees. -/
theorem Shared.last_gap {x y : Cell} (h : Shared s t) (i : Bool)
    (hs : side s i = u ++ [x]) (ht : side t i = v ++ [y]) : x.gap = y.gap := by
  obtain ⟨_,_,_,f,a,b⟩ := h
  have e := (root_label f a i hs).symm.trans (root_label f b i ht)
  simpa only [Signed.bar_bar] using congrArg Signed.bar e

private def EndAt (u : Row) (i : Nat) : Prop :=
  ∀ j ∈ names u, (names u).idxOf j ≤ (names u).idxOf i

private theorem end_iff {x : Cell} (h : (names (u ++ x::v)).Nodup) :
    EndAt (u ++ x::v) x.name ↔ v = [] := by
  simp only [EndAt,names,List.map_append,List.map_cons] at h ⊢
  have fresh : x.name ∉ u.map Cell.name := fun m =>
    (List.nodup_append.mp h).2.2 _ m _ List.mem_cons_self rfl
  constructor
  · intro atEnd
    cases v with
    | nil => rfl
    | cons y v =>
      have my : y.name ∈ x.name :: (y::v).map Cell.name :=
        List.mem_cons_of_mem _ List.mem_cons_self
      have ne : x.name ≠ y.name := fun e =>
        (List.nodup_cons.mp (List.nodup_append.mp h).2.1).1
          (List.mem_cons.mpr (.inl e))
      have fresh' : y.name ∉ u.map Cell.name := fun m =>
        (List.nodup_append.mp h).2.2 _ m _ my rfl
      have le := atEnd _ (List.mem_append_right _ my)
      simp [List.idxOf_append,fresh,fresh',List.idxOf_cons,ne] at le
      omega
  · rintro rfl j hj
    have lt := List.idxOf_lt_length_of_mem hj
    simp only [List.idxOf_append,ite_eq_right fresh,List.idxOf_cons_self,
      List.map_nil,List.length_append,List.length_cons,List.length_nil] at lt ⊢
    omega

private theorem end_split {i : Nat} (nd : (names u).Nodup) (mem : i ∈ names u)
    (h : EndAt u i) : ∃ w x, u = w ++ [x] ∧ x.name = i := by
  obtain ⟨x,m,rfl⟩ := List.mem_map.mp mem
  obtain ⟨w,p,rfl⟩ := List.mem_iff_append.mp m
  exact ⟨w,x,by rw [(end_iff nd).mp h],rfl⟩

private theorem end_expand {x : Cell} (nd : (names (expandRow d (u ++ [x]))).Nodup) :
    EndAt (expandRow d (u ++ [x])) x.name ↔ (d.fill x.gap).hidden = [] := by
  rw [expandRow_append,expandRow_cons,enlarge,show expandRow d [] = [] by rfl,
    List.append_nil] at nd ⊢
  exact end_iff nd

private theorem end_lift (h : Shared s t) (i : Bool) {j k : Nat}
    (nd : (names (side s i)).Nodup) (nd' : (names (side t i)).Nodup)
    (ms : j ∈ names (side s i)) (mt : k ∈ names (side t i))
    (cs : EndAt (side s i) j) (ct : EndAt (side t i) k)
    (ns : (names (expandRow d (side s i))).Nodup)
    (nt : (names (expandRow d (side t i))).Nodup)
    (big : EndAt (expandRow d (side s i)) j) : EndAt (expandRow d (side t i)) k := by
  obtain ⟨a,x,p,rfl⟩ := end_split nd ms cs
  obtain ⟨b,y,q,rfl⟩ := end_split nd' mt ct
  have e := h.last_gap i p q
  rw [p] at ns big
  rw [q] at nt ⊢
  rw [end_expand nt,←e]
  exact (end_expand ns).mp big

private theorem expand_distinct (ds : Distinct t) : Distinct (expandState d t) := by
  obtain ⟨x,y,p,q,h,k,ne⟩ := ds
  change names t.1 = x::p at h
  change names t.2 = y::q at k
  have head {u : Row} {i : Nat} {w : List Nat} (e : names u = i::w) :
      ∃ r, names (expandRow d u) = i::r := by
    cases u with
    | nil => contradiction
    | cons c u =>
      rw [←(List.cons.inj e).1]
      exact ⟨_,rfl⟩
  obtain ⟨u,hu⟩ := head h
  obtain ⟨v,hv⟩ := head k
  exact ⟨x,y,u,v,hu,hv,ne⟩

/-- A clear reduced target stays clear on reinsertion if the original
expanded source was clear.  The shared root prevents any insertion
after either opposing head. -/
theorem Reduction.clear (red : Reduction d l r s t) (v : Valid (expandState d s))
    (ct : Promote.Clear t) (cs : Promote.Clear (expandState d s)) :
    Proper (expandState d t) ∧ Promote.Clear (expandState d t) := by
  have w := red.valid v
  have ps := red.pair.first
  have pt := red.pair.second
  have es := Emb.expand ps v
  have et := Emb.expand pt w
  have cr := es.pull_clear ps cs
  have top : EndAt (expandRow d s.1) (Y s) := by
    rw [←show Y (expandState d s) = Y s from es.y]
    exact cs.1
  have bot : EndAt (expandRow d s.2) (X s) := by
    rw [←show X (expandState d s) = X s from es.x]
    exact fun i mi => cs.2 i (v.2.mem_iff.mpr mi)
  have up := end_lift (d := d) (j := Y s) (k := Y t) red.pair.shared false
    ps.1.1 pt.1.1 (y_mem ps) (y_mem pt) cr.1 ct.1 v.1 w.1 top
  have dn := end_lift (d := d) (j := X s) (k := X t) red.pair.shared true
    (ps.1.2.nodup ps.1.1) (pt.1.2.nodup pt.1.1)
    (ps.1.2.mem_iff.mp (x_mem ps)) (pt.1.2.mem_iff.mp (x_mem pt))
    (fun i mi => cr.2 i (ps.1.2.mem_iff.mpr mi))
    (fun i mi => ct.2 i (pt.1.2.mem_iff.mpr mi))
    (v.2.nodup v.1) (w.2.nodup w.1) bot
  have clear : Promote.Clear (expandState d t) := by
    unfold Promote.Clear
    rw [et.x,et.y]
    exact ⟨up,fun i mi => dn i (w.2.mem_iff.mp mi)⟩
  have ds : Distinct (expandState d t) := expand_distinct pt.2.1
  exact ⟨⟨w,ds,clear_irred w ds clear⟩,clear⟩

end Qwe.Rauzy.Seven
