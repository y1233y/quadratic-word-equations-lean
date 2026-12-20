import Qwe.PaperCliqueRank

/-! End of §14.2. With the two distinct finishing neighbours of the
root, the alternating cycle through the root has half-length two
precisely when the next endpoints coincide. Check this before
collecting any of the three groups. -/
namespace Qwe.Rauzy.Near
open Diagram Marked
variable {F : Frame} {s : State} {m : Place} {u v w : Row} {z : Bool}

private theorem trim_edges (u : Row) (m : Place) (z : Point) :
    endpoints (gaps m z u) = endpoints (gaps m z (u.map blankCell)) := by
  have map : u.map blankCell = (u.map blankCell).map blankCell := by
    simp [blankCell,List.map_map,Function.comp_def]
  simpa using Rigid.transfer (m := m) (n := m) (f := id) (z := z)
    map rfl (fun _ _ _ => rfl)

private theorem final_edge (u : Row) (k : Cell) (m : Place) (z : Point) :
    (exit m k,z) ∈ endpoints (gaps m z (u ++ [k])) := by
  rw [gaps_append,endpoints,List.map_append]
  exact List.mem_append_right _ List.mem_cons_self

private theorem inside (m : Place) (z : Point) (u v w : Row) :
    initial m z (w.reverse ++ B₁ :: (v.reverse ++ C₁ :: (u.reverse ++ [A]))) ∈
      (endpoints (gaps m z (u ++ B₀ :: (v ++ C₀ :: (w ++ [D]))))).map Prod.fst := by
  rw [gaps_append m z u,endpoints,List.map_append,List.map_append]
  apply List.mem_append_right
  cases eq : w.reverse with
  | nil =>
    exact List.mem_cons_self
  | cons x t =>
    have e : w = t.reverse ++ [x] := by simpa using (congrArg List.reverse eq)
    rw [e]
    let p := B₀ :: (v ++ C₀ :: t.reverse)
    have h : B₀ :: (v ++ C₀ :: ((t.reverse ++ [x]) ++ [D])) = p ++ [x,D] := by simp [p]
    rw [h,gaps_append,List.map_append,List.map_append]
    apply List.mem_append_left
    have a := auxiliary_support m (entry m x) (u := p) (by simp [p])
    have e' : entry m x ∈ (gaps m (entry m x) p).map Prod.fst :=
      a.mem_iff.mp List.mem_cons_self
    simpa [initial,List.map_map,Function.comp_def] using e'

theorem root_half_two (h : blank s = groups z u v w) (d : Displays F m s) (r : Regular F) :
    T F F.root ≠ B F F.root ∧
      (T F (B F F.root) = B F (T F F.root) ↔ z = true) := by
  have top : (endpoints (gaps m F.root (groups z u v w).1)).Perm (endpoints F.top) := by
    rw [←h,blank,←trim_edges]; exact d.top.map _
  have bot : (endpoints (gaps m F.root (groups z u v w).2)).Perm (endpoints F.bottom) := by
    rw [←h,blank,←trim_edges]; exact d.bottom.map _
  have a := d.gap_perfect r false
  have b := d.gap_perfect r true
  let l := (if z then [Z] else []) ++ u ++ B₀ :: (v ++ C₀ :: (w ++ [D]))
  let k := (if z then [Z] else []) ++ w.reverse ++ B₁ :: (v.reverse ++ C₁ :: (u.reverse ++ [A]))
  have endT : (m 4 true,F.root) ∈ endpoints F.top := top.mem_iff.mp (by
    simpa [groups,D,exit] using final_edge
      (A :: ((if z then [Z] else []) ++ u ++ B₀ :: (v ++ C₀ :: w))) D m F.root)
  have endB : (m 0 true,F.root) ∈ endpoints F.bottom := bot.mem_iff.mp (by
    simpa [groups,A,exit] using final_edge
      (D :: ((if z then [Z] else []) ++ w.reverse ++ B₁ :: (v.reverse ++ C₁ :: u.reverse))) A m F.root)
  have x : T F F.root = m 4 true := a.get (a.paired endT).2
  have y : B F F.root = m 0 true := b.get (b.paired endB).2
  have xx : T F (m 0 true) = initial m F.root l := a.get (top.mem_iff.mp List.mem_cons_self)
  have yy : B F (m 4 true) = initial m F.root k := b.get (bot.mem_iff.mp List.mem_cons_self)
  have nd := (top.symm.map Prod.fst).nodup a.nd
  change (m 0 true :: initial m F.root l :: (endpoints (gaps m F.root l)).map Prod.fst).Nodup at nd
  have fin : m 4 true ∈ (endpoints (gaps m F.root l)).map Prod.fst := by
    apply List.mem_map.mpr
    exact ⟨(_,F.root),by
      simpa [l,D,exit] using final_edge
        ((if z then [Z] else []) ++ u ++ B₀ :: (v ++ C₀ :: w)) D m F.root,rfl⟩
  rw [x,y,xx,yy]
  have sep := List.nodup_cons.mp nd
  refine ⟨fun e => sep.1 (List.mem_cons_of_mem _ (e ▸ fin)),?_⟩
  cases z
  · have no := (List.nodup_cons.mp sep.2).1
    exact iff_of_false (fun e => no (e.symm ▸ inside m F.root u v w)) (by decide)
  exact iff_of_true rfl rfl

end Qwe.Rauzy.Near
