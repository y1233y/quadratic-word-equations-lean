import Qwe.SevenRecut

/-! Reinsertion of one pair on a spliced frame. Counting the occurrences
in both orientations shows that each row gains exactly one occurrence
of the same name. A retained neighbor of the root keeps the corresponding
tail empty, which by itself implies irreducibility. -/
namespace Qwe.Rauzy.Seven.Fuse
open Diagram Promote Select
variable {F G : Frame} {D : Expansion} {x y : Point} {i : Nat}
    {m : Place} {t : State}

private def readNames (D : Expansion) (e : Arc) := names (D.fill e.2.2).hidden

private theorem count_expand (D : Expansion) (m : Place) (z : Point) (u : Row) (j : Nat) :
    2 * (names (expandRow D u)).count j = 2 * (names u).count j +
      ((gaps m z u).flatMap (readNames D)).count j := by
  induction u with
  | nil => rfl
  | cons c u ih =>
    rw [expandRow_cons,gaps,List.flatMap_append,List.count_append]
    simp only [both,List.flatMap_cons,List.flatMap_nil,List.append_nil,readNames,D.reverse,
      Contents.names_rev,List.count_append,List.count_reverse]
    rw [show names (enlarge D c ++ expandRow D u) =
      c.name :: (names (D.fill c.gap).hidden ++ names (expandRow D u)) by simp [names,enlarge],
      show names (c::u) = c.name :: names u from rfl]
    simp only [List.count_cons,List.count_append]
    omega

private theorem read_old (A B : Contents) (l : List Arc) :
    (l.map arc).flatMap (readNames (table A B)) = [] := by
  induction l with
  | nil => rfl
  | cons e l ih =>
    rw [List.map_cons,List.flatMap_cons,ih]
    simp [readNames,arc,table_code,names]

private theorem expand_support {s : Bool} {a b z : Point} {u : Row} {v : List Arc}
    {A B : Contents} {g h : Signed.Row}
    (eq : (if s then B else A) = block i g h)
    (d : (gaps m z u).Perm (cutEdges s a b v)) :
    (names (expandRow (table A B) u)).Perm (i :: names u) := by
  have one : (table A B).fill (slot s false) = block i g h := by rw [table_slot]; exact eq
  have pair : (cutEdges s a b v).flatMap (readNames (table A B)) = [i,i] := by
    rw [cutEdges,List.flatMap_append,read_old]
    simp only [both,List.flatMap_cons,List.flatMap_nil,List.append_nil,readNames,
      (table A B).reverse,one,Contents.names_rev]
    rfl
  have index := d.flatMap_right (readNames (table A B))
  rw [pair] at index
  apply List.perm_iff_count.mpr
  intro j
  have hit := count_expand (table A B) m z u j
  rw [index.count_eq] at hit
  simp only [List.count_cons,List.count_nil] at hit ⊢
  omega

theorem Cut.occurrences (p : Cut F x y i G D) (d : Displays G m t) :
    (names (expandState D t).1).Perm (i :: names t.1) ∧
    (names (expandState D t).2).Perm (i :: names t.2) := by
  obtain ⟨a,b,c,e,g,h,j,k,u,v,_,_,rfl,rfl⟩ := p.spec
  exact ⟨expand_support (s := false) (g := g) (h := h) rfl d.top,
    expand_support (s := true) (g := j) (h := k) rfl d.bottom⟩

theorem Cut.valid (p : Cut F x y i G D) (d : Displays G m t)
    (v : Valid t) (h : i ∉ names t.1) : Valid (expandState D t) := by
  obtain ⟨a,b⟩ := p.occurrences d
  exact ⟨a.symm.nodup (List.nodup_cons.mpr ⟨h,v.1⟩),
    a.trans ((List.Perm.cons i v.2).trans b.symm)⟩

abbrev ClearTop (t : State) : Prop := ∀ j, Mem t j → U t j ≤ U t (Y t)
abbrev ClearBottom (t : State) : Prop := ∀ j, Mem t j → V t j ≤ V t (X t)

private def AtEnd (u : Row) (j : Nat) : Prop :=
  ∀ n ∈ names u, (names u).idxOf n ≤ (names u).idxOf j

private theorem no_prefix {u : Row} {j k : Nat} (nd : (names u).Nodup)
    (a : AtEnd u j) (len : k < (names u).length) : j ∉ (names u).take k := by
  intro early
  obtain ⟨n,hn,head⟩ := List.mem_take_iff_getElem.mp early
  have le := a _ (List.getElem_mem len)
  rw [←head,nd.idxOf_getElem,nd.idxOf_getElem] at le
  omega

theorem ClearTop.proper (a : ClearTop t) (v : Valid t) (d : Distinct t) : Proper t := by
  refine ⟨v,d,?_⟩
  intro k pos lt eq
  apply no_prefix v.1 (j := Y t) a (k := k) (by simpa [names] using lt)
  apply eq.mem_iff.mpr
  obtain ⟨_,j,_,w,_,bot,_⟩ := d
  change names t.2 = j::w at bot
  rw [Y,bot]
  cases k
  · contradiction
  · exact List.mem_cons_self

theorem ClearBottom.proper (a : ClearBottom t) (v : Valid t) (d : Distinct t) : Proper t := by
  refine ⟨v,d,?_⟩
  intro k pos lt eq
  have endAt : AtEnd t.2 (X t) := fun j hj => a j (v.2.mem_iff.mpr hj)
  apply no_prefix (v.2.nodup v.1) endAt (k := k) (by rw [←v.2.length_eq]; simpa [names] using lt)
  apply eq.mem_iff.mp
  obtain ⟨j,_,w,_,top,_,_⟩ := d
  change names t.1 = j::w at top
  rw [X,top]
  cases k
  · contradiction
  · exact List.mem_cons_self

private theorem pull_end {u w : Row} {j : Nat} {k : Nat → Bool}
    (e : names u = (names w).filter k) (m : j ∈ names u) (a : AtEnd w j) :
    AtEnd u j := by
  intro n hn
  rw [e] at m hn ⊢
  have hj := (List.mem_filter.mp m).2
  obtain ⟨mem,keep⟩ := List.mem_filter.mp hn
  exact Nat.le_of_not_lt (fun lt => Nat.not_lt.mpr (a _ mem) ((filter_lt hj keep _).mp lt))

private theorem same_heads (D : Expansion) (t : State) :
    X (expandState D t) = X t ∧ Y (expandState D t) = Y t := by
  have hd (u : Row) : (names (expandRow D u)).headD 0 = (names u).headD 0 := by
    cases u <;> rfl
  exact ⟨hd t.1,hd t.2⟩

theorem ClearTop.pull {s : State} {k : Nat → Bool} (c : ClearTop s)
    (p : Projection.Model k s t D) (_v : Valid s) : ClearTop t := by
  have head : Y s = Y t := by rw [←p.exactRows]; exact (same_heads D t).2
  have endAt : AtEnd s.1 (Y t) := by rw [←head]; exact c
  apply pull_end p.left _ endAt
  apply p.valid.2.mem_iff.mpr
  obtain ⟨_,j,_,w,_,bot,_⟩ := p.distinct
  change names t.2 = j::w at bot
  rw [Y,bot]
  exact List.mem_cons_self

theorem ClearBottom.pull {s : State} {k : Nat → Bool} (c : ClearBottom s)
    (p : Projection.Model k s t D) (v : Valid s) : ClearBottom t := by
  have head : X s = X t := by rw [←p.exactRows]; exact (same_heads D t).1
  have endAt : AtEnd s.2 (X t) := by
    rw [←head]
    exact fun j hj => c j (v.2.mem_iff.mpr hj)
  have mx : X t ∈ names t.1 := by
    obtain ⟨j,_,w,_,top,_,_⟩ := p.distinct
    change names t.1 = j::w at top
    rw [X,top]
    exact List.mem_cons_self
  exact fun j hj => pull_end p.right (p.valid.2.mem_iff.mp mx) endAt j (p.valid.2.mem_iff.mp hj)

private theorem last_cell {u : Row} {j : Nat} (nd : (names u).Nodup)
    (a : AtEnd u j) (h : j ∈ names u) :
    ∃ w c, u = w ++ [c] ∧ c.name = j := by
  obtain ⟨c,hc,rfl⟩ := List.mem_map.mp h
  obtain ⟨w,v,rfl⟩ := List.mem_iff_append.mp hc
  cases v with
  | nil => exact ⟨w,c,rfl,rfl⟩
  | cons b v =>
    exfalso
    apply no_prefix nd a (k := (names (w ++ [c])).length) (by simp [names])
    rw [show names (w ++ c :: b :: v) = names (w ++ [c]) ++ names (b::v) by simp [names],
      List.take_left]
    simp [names]

private theorem at_last {w : Row} {c : Cell} (nd : (names (w ++ [c])).Nodup) :
    AtEnd (w ++ [c]) c.name := by
  intro j hj
  have lt := List.idxOf_lt_length_of_mem hj
  simp only [names,List.map_append,List.map_cons,List.map_nil] at nd lt ⊢
  have fresh : c.name ∉ w.map Cell.name := fun m =>
    (List.nodup_append.mp nd).2.2 _ m _ List.mem_cons_self rfl
  rw [List.idxOf_append (a := c.name),ite_eq_right fresh,List.idxOf_cons_self]
  simp only [List.length_append,List.length_cons,List.length_nil] at lt
  omega

/-- If the old root neighbor was retained, the arc out of the root
still carries the encoding of an old gap and contains no inserted cell. -/
private theorem no_insertion {u : Row} {c : Cell} {s : Bool} {a b z : Point}
    {E v : List Arc} {A B : Contents} {g h : Signed.Row}
    (sp : Splice E x y a b g h v) (nd : (E.map Prod.fst).Nodup)
    (d : (gaps m z (u ++ [c])).Perm (cutEdges s a b v))
    (nx : x ≠ partner (endpoints E) z) (ny : y ≠ partner (endpoints E) z) :
    ((table A B).fill c.gap).hidden = [] := by
  have hit : (z,exit m c,Signed.bar c.gap) ∈ cutEdges s a b v := by
    apply d.mem_iff.mp
    rw [gaps_append]
    exact List.mem_append_right _ (List.mem_cons_of_mem _ List.mem_cons_self)
  rcases List.mem_append.mp hit with fresh|old
  · rcases List.mem_cons.mp fresh with e|e
    · obtain rfl := (Prod.mk.inj e).1
      exact False.elim (nx (Splice.partner_of_mem nd sp.left_back).symm)
    · obtain rfl := (Prod.mk.inj (List.mem_singleton.mp e)).1
      exact False.elim (ny (Splice.partner_of_mem nd sp.right_back).symm)
  · obtain ⟨q,_,e⟩ := List.mem_map.mp old
    have eq : code q.2.2 = Signed.bar c.gap := (Prod.mk.inj (Prod.mk.inj e).2).2
    have rev := congrArg Signed.bar eq
    rw [←code_bar,Signed.bar_bar] at rev
    rw [←rev,table_code]

private theorem retain_end {u : Row} {j : Nat} {s : Bool} {a b z : Point}
    {E v : List Arc} {A B : Contents} {g h : Signed.Row}
    (sp : Splice E x y a b g h v) (reg : (E.map Prod.fst).Nodup)
    (d : (gaps m z u).Perm (cutEdges s a b v))
    (nx : x ≠ partner (endpoints E) z) (ny : y ≠ partner (endpoints E) z)
    (nd : (names u).Nodup) (mem : j ∈ names u) (c : AtEnd u j)
    (big : (names (expandRow (table A B) u)).Nodup) :
    AtEnd (expandRow (table A B) u) j := by
  obtain ⟨w,q,rfl,rfl⟩ := last_cell nd c mem
  have nil := no_insertion (A := A) (B := B) sp reg d nx ny
  rw [expandRow_append,expandRow_cons,enlarge,nil,show expandRow (table A B) [] = [] from rfl,
    List.append_nil] at big ⊢
  exact at_last big

private theorem keep_distinct (v : Proper t) (D : Expansion) : Distinct (expandState D t) := by
  obtain ⟨a,b,e,f,ne⟩ := heads v
  have nonempty {u : Row} {j : Nat} {l : List Nat} (p : names u = j::l) :
      ∃ w, names (expandRow D u) = (names u).headD 0 :: w := by
    cases u with
    | nil => contradiction
    | cons => exact ⟨_,rfl⟩
  obtain ⟨u,hu⟩ := nonempty e
  obtain ⟨w,hw⟩ := nonempty f
  exact ⟨X t,Y t,u,w,hu,hw,ne⟩

theorem Cut.clear_top (p : Cut F x y i G D) (d : Displays G m t)
    (v : Proper t) (h : i ∉ names t.1) (reg : Regular F)
    (c : ClearTop t) (a : x ≠ T F F.root) (b : y ≠ T F F.root) :
    Proper (expandState D t) ∧ ClearTop (expandState D t) := by
  have w := p.valid d v.1 h
  suffices top : ClearTop (expandState D t) from ⟨top.proper w (keep_distinct v D),top⟩
  unfold ClearTop
  rw [(same_heads D t).2]
  obtain ⟨_,_,_,_,g,k,j,l,_,_,sp,_,rfl,rfl⟩ := p.spec
  exact retain_end (s := false) (A := block i g k) (B := block i j l)
    sp reg.top d.top a b v.1.1 (y_mem v) c w.1

theorem Cut.clear_bottom (p : Cut F x y i G D) (d : Displays G m t)
    (v : Proper t) (h : i ∉ names t.1) (reg : Regular F)
    (c : ClearBottom t) (a : x ≠ B F F.root) (b : y ≠ B F F.root) :
    Proper (expandState D t) ∧ ClearBottom (expandState D t) := by
  have w := p.valid d v.1 h
  suffices bot : ClearBottom (expandState D t) from ⟨bot.proper w (keep_distinct v D),bot⟩
  unfold ClearBottom
  rw [(same_heads D t).1]
  obtain ⟨_,_,_,_,g,k,j,l,_,_,_,sp,rfl,rfl⟩ := p.spec
  have bot := retain_end (s := true) (A := block i g k) (B := block i j l)
    sp reg.bottom d.bottom a b (v.1.2.nodup v.1.1) (v.1.2.mem_iff.mp (x_mem v))
    (fun n hn => c n (v.1.2.mem_iff.mpr hn)) (w.2.nodup w.1)
  exact fun n hn => bot n (w.2.mem_iff.mp hn)

theorem Cut.clear (p : Cut F x y i G D) (d : Displays G m t)
    (v : Proper t) (h : i ∉ names t.1) (reg : Regular F)
    (c : Promote.Clear t) (a : x ≠ T F F.root) (b : y ≠ T F F.root)
    (j : x ≠ B F F.root) (k : y ≠ B F F.root) :
    Proper (expandState D t) ∧ Promote.Clear (expandState D t) := by
  obtain ⟨w,top⟩ := p.clear_top d v h reg c.1 a b
  exact ⟨w,top,(p.clear_bottom d v h reg c.2 j k).2⟩

end Qwe.Rauzy.Seven.Fuse
