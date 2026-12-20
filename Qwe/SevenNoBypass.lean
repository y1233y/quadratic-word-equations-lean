import Qwe.SevenRaise

/-! When the hidden pairs form a tree, an edge in a projection
whose endpoints already lie on the same original cycle cannot have
skipped a hidden name. Otherwise its first skipped pair could be
bypassed using the rest of the edge and the original cycle. -/
namespace Qwe.Rauzy.Seven
open Diagram

variable {s t u : State} {F G : Frame} {m : Place} {D : Expansion}
    {x y z : Point} {g : Signed.Row} {w : Row}

private theorem occurrence (D : Expansion) (h : (x,y,g) ∈ gaps m z w) :
    ∃ c ∈ w, (names (D.fill g).hidden).Perm (names (D.fill c.gap).hidden) := by
  induction w with
  | nil => contradiction
  | cons c w ih =>
    rcases List.mem_append.mp h with here|rest
    · refine ⟨c,List.mem_cons_self,?_⟩
      rcases List.mem_cons.mp here with eq|eq
      · rw [(Prod.mk.inj (Prod.mk.inj eq).2).2]
      · rw [(Prod.mk.inj (Prod.mk.inj (List.mem_singleton.mp eq)).2).2,D.reverse,
          Contents.names_rev]
        exact List.reverse_perm _
    · obtain ⟨a,m,h⟩ := ih rest
      exact ⟨a,List.mem_cons_of_mem _ m,h⟩

private theorem skipped (nd : (names (expandRow D w)).Nodup)
    (h : (x,y,g) ∈ gaps m z w) :
    (names (D.fill g).hidden).Nodup ∧
      ∀ i ∈ names (D.fill g).hidden, i ∈ names (expandRow D w) ∧ i ∉ names w := by
  obtain ⟨c,mem,order⟩ := occurrence D h
  have first := List.perm_cons_erase mem
  have big : (names (expandRow D w)).Perm (c.name ::
      (names (D.fill c.gap).hidden ++ names (expandRow D (w.erase c)))) := by
    have perm := (first.flatMap_right (enlarge D)).map Cell.name
    simpa only [expandRow,names,List.flatMap_cons,enlarge,List.cons_append,
      List.map_cons,List.map_append] using perm
  obtain ⟨free,tail⟩ := List.nodup_cons.mp (big.nodup nd)
  obtain ⟨good,_,apart⟩ := List.nodup_append.mp tail
  refine ⟨order.symm.nodup good,?_⟩
  intro i hit
  have present := order.mem_iff.mp hit
  have left := List.mem_append_left (names (expandRow D (w.erase c))) present
  refine ⟨big.mem_iff.mpr (List.mem_cons_of_mem _ left),?_⟩
  intro retained
  rcases List.mem_cons.mp ((first.map Cell.name).mem_iff.mp retained) with e|r
  · exact free (e ▸ left)
  · exact apart _ present _ (names_expandRow D _ r) rfl

theorem joined_forward {A : Nat → Prop}
    (inside : Fuse.forward m x y g w ⊆ F.top ++ F.bottom)
    (allowed : ∀ i ∈ names w, A i) : Joined F m A x y := by
  induction w generalizing x g with
  | nil => exact .cycle (.edge (inside List.mem_cons_self))
  | cons c w ih =>
    have cross : Joined F m A (entry m c) (exit m c) := by
      have hc := allowed _ List.mem_cons_self
      unfold entry exit
      cases c.sign
      · exact .pair hc
      · exact .symm (.pair hc)
    refine .trans (.cycle (.edge (inside List.mem_cons_self))) (.trans cross ?_)
    exact ih (fun _ h => inside (List.mem_cons_of_mem _ h))
      (fun i h => allowed _ (List.mem_cons_of_mem _ h))

theorem empty_of_cycle (v : Proper s) (d : Displays F m s) (reg : Regular F)
    (p : Marked.Projects s t) (q : Marked.Q t) (six : Marked.mu s = 6)
    (con : Marked.Connected F x y)
    (inside : Fuse.forward m x y g w ⊆ F.top ++ F.bottom)
    (nd : (names w).Nodup) (hidden : ∀ i ∈ names w, Hidden s t i) : w = [] := by
  cases w with
  | nil => rfl
  | cons c w =>
    have first := (List.nodup_cons.mp nd).1
    let A := fun i => Hidden s t i ∧ i ≠ c.name
    have rem : Joined F m A (exit m c) y :=
      joined_forward (g := c.gap) (w := w) (fun _ h => inside (List.mem_cons_of_mem _ h))
        (fun i h => ⟨hidden _ (List.mem_cons_of_mem _ h),fun e => first (e ▸ h)⟩)
    have path : Joined F m A (entry m c) (exit m c) :=
      .trans (.symm (.cycle (.edge (inside List.mem_cons_self))))
        (.trans (.cycle con) (.symm rem))
    apply False.elim
    apply hidden_bridge v d reg p q six (hidden _ List.mem_cons_self)
    unfold entry exit at path
    cases h : c.sign <;> rw [h] at path
    · exact path
    · exact .symm path

private theorem row_names (v : Valid s) (b : Bool) : (names s.1).Perm (names (side s b)) := by
  cases b
  · exact .rfl
  · exact v.2

theorem projected_segment (v : Proper s) (d : Displays F m s)
    (pr : Marked.Projects s u) (vu : Proper u) (e : Displays G m u)
    (rg : Regular G) (root : G.root = F.root) (sub : names t.1 ⊆ names u.1)
    (b : Bool) (hx : x ∈ G.points)
    (h : partner (endpoints (G.row b)) x = y) :
    ∃ g w, Fuse.forward m x y g w ⊆ F.row b ∧ (names w).Nodup ∧
      ∀ i ∈ names w, Hidden s t i := by
  obtain ⟨_,D,_,_,model⟩ := pr
  obtain ⟨⟨x,a,g⟩,edge,rfl⟩ := List.mem_map.mp ((rg.row_support b).mem_iff.mpr hx)
  have ay := (Splice.partner_of_mem (rg.row_nodup b) edge).symm.trans h
  subst a
  have full := d.row b
  rw [←model.exactRows,←root] at full
  have split : ((G.row b).flatMap (Fuse.splitArc m D)).Perm (F.row b) := by
    have expanded := ((raise_display D e).row b).symm.trans full
    cases b <;> exact expanded
  have inside : Fuse.forward m x y (D.fill g).first (D.fill g).hidden ⊆ F.row b :=
    fun _ ha => split.mem_iff.mp (List.mem_flatMap.mpr ⟨_,edge,ha⟩)
  have eq : expandRow D (side u b) = side s b := by
    rw [←model.exactRows]; cases b <;> rfl
  have nd : (names (expandRow D (side u b))).Nodup := by
    rw [eq]
    exact (row_names v.1 b).nodup v.1.1
  obtain ⟨fresh,info⟩ := skipped nd ((e.row b).mem_iff.mpr edge)
  have hidden (i : Nat) (hi : i ∈ names (D.fill g).hidden) : Hidden s t i := by
    obtain ⟨hit,miss⟩ := info i hi
    rw [eq] at hit
    exact ⟨(row_names v.1 b).mem_iff.mpr hit,
      fun ht => miss ((row_names vu.1 b).mem_iff.mp (sub ht))⟩
  exact ⟨_,_,inside,fresh,hidden⟩

theorem no_bypass_row (v : Proper s) (d : Displays F m s) (reg : Regular F)
    (p : Marked.Projects s t) (q : Marked.Q t) (six : Marked.mu s = 6)
    (pr : Marked.Projects s u) (vu : Proper u) (e : Displays G m u)
    (rg : Regular G) (root : G.root = F.root) (sub : names t.1 ⊆ names u.1)
    (b : Bool) (hx : x ∈ G.points) (con : Marked.Connected F x y)
    (h : partner (endpoints (G.row b)) x = y) :
    partner (endpoints (F.row b)) x = y := by
  obtain ⟨_,_,inside,fresh,hidden⟩ := projected_segment v d pr vu e rg root sub b hx h
  have all : F.row b ⊆ F.top ++ F.bottom := by
    cases b
    · exact fun _ m => List.mem_append_left _ m
    · exact fun _ m => List.mem_append_right _ m
  have empty := empty_of_cycle v d reg p q six con (List.Subset.trans inside all) fresh hidden
  rw [empty,Fuse.forward] at inside
  exact Splice.partner_of_mem (reg.row_nodup b) (inside List.mem_cons_self)

theorem no_bypass (v : Proper s) (d : Displays F m s) (reg : Regular F)
    (p : Marked.Projects s t) (q : Marked.Q t) (six : Marked.mu s = 6)
    (pr : Marked.Projects s u) (vu : Proper u) (e : Displays G m u)
    (rg : Regular G) (root : G.root = F.root) (sub : names t.1 ⊆ names u.1)
    (hx : x ∈ G.points) (con : Marked.Connected F x y) (h : T G x = y) : T F x = y :=
  no_bypass_row v d reg p q six pr vu e rg root sub false hx con h

theorem no_bypass_bottom (v : Proper s) (d : Displays F m s) (reg : Regular F)
    (p : Marked.Projects s t) (q : Marked.Q t) (six : Marked.mu s = 6)
    (pr : Marked.Projects s u) (vu : Proper u) (e : Displays G m u)
    (rg : Regular G) (root : G.root = F.root) (sub : names t.1 ⊆ names u.1)
    (hx : x ∈ G.points) (con : Marked.Connected F x y) (h : B G x = y) : B F x = y :=
  no_bypass_row v d reg p q six pr vu e rg root sub true hx con h

end Qwe.Rauzy.Seven
