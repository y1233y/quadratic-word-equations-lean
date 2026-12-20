import Qwe.CycleRigid
import Qwe.InvColorPins
/-! Counting on the actual points of the diagram. One representative
placement supplies the coordinates. In addition to the root, we may
prescribe the common start, leaving at most one free cycle. -/
namespace Qwe.Rauzy.Near
open Diagram Marked

variable {F : Frame} {s t w : State} {m n l : Place} {f g : Point → Point} {x y : Point}

structure Align (F : Frame) (s : State) (m : Place)
    (t : State) (n : Place) (f : Point → Point) : Prop where
  target : Displays F n t
  same : blank s = blank t
  root : f F.root = F.root
  pins : ∀ i ∈ names s.1, ∀ b, f (m i b) = n i b

theorem align_valid (d : Displays F m s) (r : Regular F) (v : Valid s) (distinct : Distinct s) (e : Displays F n t)
    (same : blank s = blank t) : ∃ f, Align F s m t n f := by
  obtain ⟨_,f,a,b⟩ := Rigid.points_valid d e r v distinct same
  exact ⟨f,e,same,a,b⟩

theorem align (d : Displays F m s) (r : Regular F) (v : Proper s) (e : Displays F n t)
    (same : blank s = blank t) : ∃ f, Align F s m t n f :=
  align_valid d r v.1 v.2.1 e same

namespace Align

theorem start (h : Align F s m t n f) :
    f (initial m F.root s.1) = initial n F.root t.1 := by
  rw [←Rigid.same_initial n _ (congrArg Prod.fst h.same)]
  cases e : s.1 with
  | nil => exact h.root
  | cons c u => exact h.pins c.name (by rw [e]; exact List.mem_cons_self) _

theorem edge_valid (h : Align F s m t n f) (d : Displays F m s) (v : Valid s)
    {b : Bool} {u : Signed.Row} (a : (x,y,u) ∈ F.row b) :
    (f x,f y) ∈ endpoints (F.row b) := by
  have sub : names (side s b) ⊆ names s.1 := by
    cases b
    · exact List.Subset.refl _
    · exact v.2.symm.subset
  have rows : (side s b).map blankCell = (side t b).map blankCell := by
    cases b
    · exact congrArg Prod.fst h.same
    · exact congrArg Prod.snd h.same
  have eq := Rigid.transfer rows h.root (fun i hi => h.pins i (sub hi))
  have arc : (x,y) ∈ endpoints (F.row b) :=
    List.mem_map_of_mem (f := fun q : Arc => (q.1,q.2.1)) a
  apply ((h.target.row b).map (fun q : Arc => (q.1,q.2.1))).mem_iff.mp
  change (f x,f y) ∈ endpoints (gaps n F.root (side t b))
  rw [←eq]
  exact List.mem_map_of_mem (f := fun p : Pair => (f p.1,f p.2))
    (((d.row b).map (fun q : Arc => (q.1,q.2.1))).mem_iff.mpr arc)

theorem edge (h : Align F s m t n f) (d : Displays F m s) (v : Proper s)
    {b : Bool} {u : Signed.Row} (a : (x,y,u) ∈ F.row b) :
    (f x,f y) ∈ endpoints (F.row b) :=
  h.edge_valid d v.1 a

theorem image_valid (h : Align F s m t n f) (d : Displays F m s)
    (v : Valid s) (r : Regular F) (hx : x ∈ F.points) : f x ∈ F.points := by
  obtain ⟨⟨a,b,u⟩,hit,e⟩ := List.mem_map.mp hx
  change a = x at e
  subst a
  have arc := h.edge_valid d v (b := false) hit
  exact (d.gap_perfect r false).support.mem_iff.mp
    (List.mem_map_of_mem (f := Prod.fst) arc)

theorem image (h : Align F s m t n f) (d : Displays F m s)
    (v : Proper s) (r : Regular F) (hx : x ∈ F.points) : f x ∈ F.points :=
  h.image_valid d v.1 r hx

theorem propagate (h : Align F s m t n f) (j : Align F s m w l g)
    (d : Displays F m s) (v : Proper s) (r : Regular F) (path : Connected F x y) :
    f x = g x ↔ f y = g y := by
  have step {x y} (b : Bool) {u} (a : (x,y,u) ∈ F.row b) : f x = g x ↔ f y = g y := by
    have p := d.gap_perfect r b
    have l := h.edge d v a
    have k := j.edge d v a
    constructor
    · intro e
      rw [e] at l
      exact (p.get l).symm.trans (p.get k)
    intro e
    rw [e] at l
    exact (p.get (p.paired l).2).symm.trans (p.get (p.paired k).2)
  induction path with
  | self => exact Iff.rfl
  | edge a =>
    rcases List.mem_append.mp a with up|dn
    · exact step false up
    · exact step true dn
  | symm _ ih => exact ih.symm
  | trans _ _ ih jh => exact ih.trans jh

theorem equal_valid (h : Align F s m t n f) (j : Align F s m w l g)
    (v : Valid t) (r : Regular F) (eq : ∀ x ∈ F.points, f x = g x) (d : Displays F m s)
    (vs : Valid s) (dist : Distinct s) : t = w := by
  have same := h.same.symm.trans j.same
  have namesEq : names s.1 = names t.1 := by
    have e := congrArg (fun p : State => names p.1) h.same
    simpa [names,blank,List.map_map,Function.comp_def,blankCell] using e
  have source (i : Nat) (hi : i ∈ names s.1) (b : Bool) : m i b ∈ F.points := by
    have mem := List.mem_append_left [F.root] (ends_pin m b hi)
    rw [sources] at mem
    rcases List.mem_cons.mp mem with first|later
    · rw [first]
      exact (show Trace.Good F m s from ⟨r,d,vs,dist⟩).origin_mem
    · exact (d.top.map Prod.fst).mem_iff.mp later
  have pins (i) (mem : i ∈ names t.1) (b) : id (n i b) = l i b := by
    rw [←namesEq] at mem
    exact (h.pins i mem b).symm.trans ((eq _ (source i mem b)).trans
      (j.pins i mem b))
  exact Prod.ext
    (Rigid.recover (b := false) r (congrArg Prod.fst same) h.target.top.subset
      j.target.top.subset (fun _ _ => rfl) pins)
    (Rigid.recover (b := true) (f := id) r (congrArg Prod.snd same) h.target.bottom.subset
      j.target.bottom.subset (fun _ _ => rfl) (fun i hi => pins i (v.2.mem_iff.mpr hi)))

theorem equal (h : Align F s m t n f) (j : Align F s m w l g)
    (v : Proper t) (r : Regular F) (eq : ∀ x ∈ F.points, f x = g x) (d : Displays F m s)
    (vs : Proper s) : t = w :=
  h.equal_valid j v.1 r eq d vs.1 vs.2.1

end Align
end Qwe.Rauzy.Near
