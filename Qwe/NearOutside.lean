import Qwe.PaperRootFour
import Qwe.CutFrame

/-! The marker Z forces a four-point root cycle. All remaining
points are outside this cycle. Filtering the original frame to the
nonparallel support keeps the directed labels unique. -/
namespace Qwe.Rauzy.Near
open Diagram Marked
variable {F : Frame} {s : State} {m : Place} {u : Row}
  {a b c x y z : Point}

theorem core_indexed (idx : Indexed F) (d : Displays F m s) (r : Regular F) :
    Indexed (Cuts.core F) := by
  intro j
  have eq : (Cuts.core F).row j = (F.points.filter (freePoint F)).map (Cuts.read F j) :=
    by cases j <;> rfl
  rw [eq]
  have nd := ((Cuts.row d r j).map (fun a => a.2.2)).symm.nodup (idx j)
  exact nd.sublist ((List.filter_sublist.map _).map _)

private theorem trim (u : Row) (m : Place) (z : Point) :
    endpoints (gaps m z u) = endpoints (gaps m z (u.map blankCell)) := by
  have map : u.map blankCell = (u.map blankCell).map blankCell := by
    simp [blankCell,List.map_map,Function.comp_def]
  simpa using Rigid.transfer (m := m) (n := m) (f := id) (z := z)
    map rfl (fun _ _ _ => rfl)

private theorem last (u : Row) (k : Cell) (m : Place) (z : Point) :
    (exit m k,z) ∈ endpoints (gaps m z (u ++ [k])) := by
  rw [gaps_append,endpoints,List.map_append]
  exact List.mem_append_right _ List.mem_cons_self

theorem normal_edges (h : blank s = normal true u) (d : Displays F m s) (r : Regular F) :
    (m 0 true, m 1 false) ∈ endpoints F.top ∧ (m 4 true,F.root) ∈ endpoints F.top ∧
    (m 4 true, m 1 false) ∈ endpoints F.bottom ∧ (m 0 true,F.root) ∈ endpoints F.bottom := by
  have top : (endpoints (gaps m F.root (normal true u).1)).Perm (endpoints F.top) := by
    rw [←h,blank,←trim]; exact d.top.map _
  have bot : (endpoints (gaps m F.root (normal true u).2)).Perm (endpoints F.bottom) := by
    rw [←h,blank,←trim]; exact d.bottom.map _
  have az : (m 0 true,m 1 false) ∈ endpoints F.top := top.mem_iff.mp List.mem_cons_self
  have dr : (m 4 true,F.root) ∈ endpoints F.top := top.mem_iff.mp (by
    simpa [normal,D,exit] using last (A :: Z :: B₀ :: (u ++ [C₀])) D m F.root)
  have ar : (m 0 true,F.root) ∈ endpoints F.bottom := bot.mem_iff.mp (by
    simpa [normal,A,exit] using last (D :: Z :: B₁ :: (u.reverse ++ [C₁])) A m F.root)
  -- The fourth side of the root cycle is forced by the Z case of §14.2.
  have four := (root_half_two (h.trans (groups_normal true u).symm) d r).2.mpr rfl
  have a := d.gap_perfect r false
  have b := d.gap_perfect r true
  have t : T F F.root = m 4 true := a.get (a.paired dr).2
  have q : B F F.root = m 0 true := b.get (b.paired ar).2
  have f : T F (m 0 true) = m 1 false := a.get az
  rw [t,q,f] at four
  have mem : m 4 true ∈ F.points :=
    a.support.mem_iff.mp (List.mem_map_of_mem (f := Prod.fst) dr)
  obtain ⟨⟨p,z⟩,e,eq⟩ := List.mem_map.mp (b.support.mem_iff.mpr mem)
  change p = m 4 true at eq
  subst p
  have endZ : m 1 false = z := four.trans (b.get e)
  exact ⟨az,dr,by rw [endZ]; exact e,ar⟩

private theorem paired_in {l : List Pair} {p : List Point} (ok : Perfect p l)
    (left : (a,z) ∈ l) (right : (b,c) ∈ l) (edge : (x,y) ∈ l) :
    x ∈ [c,a,b,z] → y ∈ [c,a,b,z] := by
  intro m
  have e := ok.get edge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at m ⊢
  rcases m with rfl|rfl|rfl|rfl
  · exact .inr (.inr (.inl (e.symm.trans (ok.get (ok.paired right).2))))
  · exact .inr (.inr (.inr (e.symm.trans (ok.get left))))
  · exact .inl (e.symm.trans (ok.get right))
  · exact .inr (.inl (e.symm.trans (ok.get (ok.paired left).2)))

def rootFour (F : Frame) (m : Place) := [F.root,m 0 true,m 4 true,m 1 false]

theorem normal_root (h : blank s = normal true u) (d : Displays F m s) (r : Regular F)
    (p : Connected F x y) : x ∈ rootFour F m ↔ y ∈ rootFour F m := by
  obtain ⟨a,b,c,e⟩ := normal_edges h d r
  have move {l : List Pair} {i j w z : Point} (ok : Perfect F.points l)
      (u : (i,m 1 false) ∈ l) (v : (j,F.root) ∈ l) (edge : (w,z) ∈ l) :
      w ∈ [F.root,i,j,m 1 false] ↔ z ∈ [F.root,i,j,m 1 false] :=
    ⟨paired_in ok u v edge,paired_in ok u v (ok.paired edge).2⟩
  induction p with
  | self => exact Iff.rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih ij => exact ih.trans ij
  | @edge x y g mem =>
    rcases List.mem_append.mp mem with t | b'
    · exact move (d.gap_perfect r false) a b (List.mem_map_of_mem (f := fun q : Arc => (q.1,q.2.1)) t)
    · have sw := move (d.gap_perfect r true) c e
        (List.mem_map_of_mem (f := fun q : Arc => (q.1,q.2.1)) b')
      simp [rootFour] at sw ⊢
      grind

theorem normal_outside (_v : Proper s) (h : blank s = normal true u)
    (d : Displays F m s) (r : Regular F) :
    ∃ p ∈ F.points, ¬Connected F F.root p := by
  apply Classical.byContradiction
  intro no
  have sub : F.points ⊆ rootFour F m := by
    intro p mp
    have hit : Connected F F.root p := Classical.byContradiction fun n => no ⟨p,mp,n⟩
    exact (normal_root h d r hit).mp List.mem_cons_self
  have small := r.top.length_le_of_subset sub
  have len : F.points.length = 2 * s.1.length := by
    simpa [Frame.points] using d.top.length_eq.symm.trans (gaps_length ..)
  have card := congrArg (fun t : State => t.1.length) h
  simp [blank,normal] at card
  change F.points.length ≤ 4 at small
  omega

end Qwe.Rauzy.Near
