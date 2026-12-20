import Qwe.PaperDiagramCount
import Qwe.EightPort
import Qwe.EightFrame
import Qwe.SevenReinsert

/-! The seven-name condition after either deletion at a transition.
Only one of the two tails needs to be clear in this argument. -/
namespace Qwe.Rauzy.EightPairs
open Diagram Select Seven Seven.Fuse Promote
variable {s t u : State} {F : Frame} {p : Nat → Point} {m : Place}
  {l r : Parity.Tag} {i k : Nat} {e : Pair}

private theorem arc {a : Point} {E : List Arc} (h : a ∈ E.map Prod.fst)
    (nd : (E.map Prod.fst).Nodup) : ∃ g, (a,partner (endpoints E) a,g) ∈ E := by
  obtain ⟨⟨a,b,g⟩,ha,rfl⟩ := List.mem_map.mp h
  exact ⟨g,by rw [Splice.partner_of_mem nd ha]; exact ha⟩

theorem Coordinates.whole (c : Coordinates F 7 7 p) (reg : Regular F)
    (x y : Point) (hx : x ∈ F.points) (hy : y ∈ F.points) : Marked.Connected F x y := by
  have visit (i : Nat) (hi : i < 14) : Marked.Connected F (p 0) (p i) := by
    induction i with
    | zero => exact .self _
    | succ i ih =>
      have small : i < 2*7 := by omega
      apply (ih (by omega)).trans
      by_cases h : i % 2 = 0
      · obtain ⟨g,hg⟩ := arc (c.mem small) reg.top
        change (p i,Diagram.T F (p i),g) ∈ F.top at hg
        rw [c.top i small,T,ite_eq_left h] at hg
        exact .edge (List.mem_append_left _ hg)
      · obtain ⟨g,hg⟩ := arc (reg.shared.mem_iff.mp (c.mem small)) reg.bottom
        change (p i,Diagram.B F (p i),g) ∈ F.bottom at hg
        rw [c.bottom i small,lower,ite_eq_right h,ite_eq_right (by omega),
          ite_eq_right (by omega)] at hg
        exact .edge (List.mem_append_right _ hg)
  obtain ⟨i,hi,rfl⟩ := c.preimage hx
  obtain ⟨j,hj,rfl⟩ := c.preimage hy
  exact (visit i hi).symm.trans (visit j hj)

theorem Coordinates.base (c : Coordinates F 7 7 p) (reg : Regular F)
    (d : Displays F m s) (v : Proper s) (b : Base s) : Marked.Q s := by
  have n := c.points.length_eq
  have size := d.top.length_eq
  rw [gaps_length] at size
  simp only [List.length_map,List.length_range,Frame.points] at n
  refine ⟨v,by omega,?_,(visible_of_base v b).projects v.1 v.2.1⟩
  classical
  rw [Seven.count_classes v d reg]
  have first : p 0 ∈ F.points := c.mem (by decide)
  have sub : Marked.classes F ⊆ [Marked.Connected F (p 0)] := by
    intro a ha
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp (List.mem_eraseDups.mp ha)
    exact List.mem_singleton.mpr ((Marked.same_class _ _).mpr (c.whole reg _ _ hx first))
  exact Nat.le_antisymm ((Seven.classes_nodup F).length_le_of_subset sub)
    (List.length_pos_of_mem (Marked.classes_mem _ first))

def Tail (s : State) := ClearTop s ∨ ClearBottom s

theorem Tail.omit (a : Tail s) (v : Proper s) (o : Other s i) :
    Proper (eraseOne s i) := by
  let keep := fun x => x != i
  have ready (u : Row) (n : names u ≠ []) (ne : i ≠ (names u).headD 0) :
      Plus.Ready keep u := by
    cases u with
    | nil => exact False.elim (n rfl)
    | cons x u => exact ⟨_,_,rfl,bne_iff_ne.mpr (Ne.symm ne)⟩
  obtain ⟨_,_,tx,by',_⟩ := heads v
  obtain ⟨w,D,q⟩ := Projection.project keep v.1 v.2.1
    (ready _ (by simp [tx]) o.2.1) (ready _ (by simp [by']) o.2.2)
  apply (Bare.of_blank q.blank_restrict.symm).proper
  rcases a with h|h
  · exact (h.pull q v.1).proper q.valid q.distinct
  · exact (h.pull q v.1).proper q.valid q.distinct

/-- A single six-variable pattern serves both projections. In particular
the order of the two deletions does not enter the proof of membership. -/
theorem Coordinates.port (c : Coordinates F 8 k p) (reg : Regular F)
    (lo : 2 ≤ k) (hi : k ≤ 8) (a : Admissible k e) (d : Displays F m s)
    (v : Proper s) (tail : Tail s) (uniq : Parity.Unique l r s)
    (o : Other s i) (x : m i false = p e.1) (y : m i true = p e.2)
    (w : Proper t) (b : Base t) (small : Emb t s id) (fresh : i ∉ names t.1) :
    Port F (p e.1) (p e.2) s := by
  obtain ⟨u,G,D,cut,du,_,perm,blanked,eu⟩ := Fuse.project v d uniq o
  rw [x,y] at cut
  have vu := (Bare.of_blank blanked).proper (tail.omit v o)
  have back : Emb u s id := eu ▸ Emb.expand vu (show Valid (expandState D u) by rw [eu]; exact v.1)
  have sub : names t.1 ⊆ names u.1 := fun j hj =>
    (List.mem_cons.mp (perm.mem_iff.mp (small.mem hj))).resolve_left (fun h => fresh (h ▸ hj))
  obtain ⟨_,coords⟩ := c.seven reg d.reversible lo hi a cut
  have q := coords.base (cut.regular reg) du vu ((small.factor back sub).base w b)
  exact ⟨_,_,false,d,o,q.of_blank blanked.symm,x,y⟩

end Qwe.Rauzy.EightPairs
