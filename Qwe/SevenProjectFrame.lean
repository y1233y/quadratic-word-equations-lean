import Qwe.SevenUnfuse
import Qwe.LiftProject

/-! Project a displayed state onto any set of retained names. Splitting
each directed gap adds one source per hidden occurrence. Uniqueness of
sources makes those additional points disjoint from all retained points.
Thus an original edge with both endpoints retained is still an edge. -/
namespace Qwe.Rauzy.Projection
open Diagram Seven.Fuse

variable {s t : State} {F G : Frame} {m : Place} {D : Expansion} {keep : Nat → Bool}

private def extra (m : Place) (D : Expansion) (e : Arc) : List Point :=
  (D.fill e.2.2).hidden.map (exit m)

private theorem forward_sources (m : Place) (a b : Point) (g : Signed.Row) (u : Row) :
    (forward m a b g u).map Prod.fst = a :: u.map (exit m) := by
  induction u generalizing a g with
  | nil => rfl
  | cons c u ih => rw [forward,List.map_cons,ih]; rfl

private theorem split_sources (m : Place) (D : Expansion) (es : List Arc) :
    ((es.flatMap (splitArc m D)).map Prod.fst).Perm
      (es.map Prod.fst ++ es.flatMap (extra m D)) := by
  induction es with
  | nil => exact .rfl
  | cons e es ih =>
    have eq : (splitArc m D e).map Prod.fst = e.1 :: extra m D e :=
      forward_sources _ _ _ _ _
    rw [List.flatMap_cons,List.map_append,eq,List.map_cons,List.flatMap_cons,
      List.cons_append,List.cons_append]
    exact .cons _ ((ih.append_left _).trans (List.perm_append_comm_assoc ..))

private theorem split_row (p : Model keep s t D) (d : Displays F m s)
    (dt : Displays G m t) (root : G.root = F.root) (b : Bool) :
    ((G.row b).flatMap (splitArc m D)).Perm (F.row b) := by
  have small := dt.row b
  rw [root] at small
  have large := d.row b
  have eq : side s b = expandRow D (side t b) := by
    rw [← p.exactRows]; cases b <;> rfl
  rw [eq] at large
  exact (small.symm.flatMap_right _).trans ((expand_gaps _ _ _ _).symm.trans large)

private theorem support (p : Model keep s t D) (d : Displays F m s)
    (dt : Displays G m t) (root : G.root = F.root) (b : Bool) :
    ((F.row b).map Prod.fst).Perm
      ((G.row b).map Prod.fst ++ (G.row b).flatMap (extra m D)) :=
  ((split_row p d dt root b).symm.map Prod.fst).trans (split_sources _ _ _)

theorem Model.display (p : Model keep s t D) (d : Displays F m s) (r : Regular F) :
    ∃ G, Regular G ∧ Displays G m t ∧ G.root = F.root ∧ G.points ⊆ F.points := by
  let G : Frame := ⟨F.root,gaps m F.root t.1,gaps m F.root t.2⟩
  have meet : initial m F.root t.1 = initial m F.root t.2 := by
    have eq := d.meet
    rw [← p.exactRows] at eq
    simpa only [expandState,expand_initial] using eq
  have dt : Displays G m t := ⟨meet,.rfl,.rfl⟩
  have nd (b : Bool) : ((G.row b).map Prod.fst).Nodup :=
    (List.nodup_append.mp ((support p d dt rfl b).nodup (r.row_nodup b))).1
  refine ⟨G,⟨nd false,nd true,shared_support m F.root p.valid.2 meet⟩,dt,rfl,?_⟩
  exact fun _ h => (support p d dt rfl false).mem_iff.mpr (List.mem_append_left _ h)

private theorem head (m : Place) (D : Expansion) (x y : Point) (g : Signed.Row) :
    (x,initial m y (D.fill g).hidden,(D.fill g).first) ∈ splitArc m D (x,y,g) := by
  simp only [splitArc]
  cases (D.fill g).hidden <;> exact List.mem_cons_self

private theorem hidden_entry {x y : Point} {g : Signed.Row} {c : Cell} {u : Row}
    (h : (D.fill g).hidden = c :: u) :
    entry m c ∈ extra m D (y,x,Signed.bar g) := by
  simp only [extra,D.reverse,Contents.rev,h,Contents.invert,List.map_append,List.map_cons,
    List.map_nil,exit,Bool.not_not,entry]
  exact List.mem_append_right _ List.mem_cons_self

private theorem keep_edge (p : Model keep s t D) (d : Displays F m s) (r : Regular F)
    (dt : Displays G m t) (rg : Regular G) (root : G.root = F.root)
    {x y : Point} (hx : x ∈ G.points) (hy : y ∈ G.points) (b : Bool)
    (edge : partner (endpoints (F.row b)) x = y) :
    partner (endpoints (G.row b)) x = y := by
  obtain ⟨⟨x,z,g⟩,small,rfl⟩ := List.mem_map.mp ((rg.row_support b).mem_iff.mpr hx)
  have large := (split_row p d dt root b).mem_iff.mp
    (List.mem_flatMap.mpr ⟨_,small,head m D x z g⟩)
  have eq := (Splice.partner_of_mem (r.row_nodup b) large).symm.trans edge
  rw [Splice.partner_of_mem (rg.row_nodup b) small]
  cases h : (D.fill g).hidden with
  | nil => rw [h] at eq; exact eq
  | cons c u =>
    rw [h] at eq
    have overlap : entry m c ∈ (G.row b).flatMap (extra m D) :=
      List.mem_flatMap.mpr ⟨_,dt.reverse small,hidden_entry h⟩
    have nd := (support p d dt root b).nodup (r.row_nodup b)
    exact False.elim ((List.nodup_append.mp nd).2.2 _ ((rg.row_support b).mem_iff.mpr hy)
      _ overlap eq.symm)

theorem Model.survive (p : Model keep s t D) (d : Displays F m s) (r : Regular F)
    (dt : Displays G m t) (rg : Regular G) (root : G.root = F.root)
    {x y : Point} (hx : x ∈ G.points) (hy : y ∈ G.points) :
    (T F x = y → T G x = y) ∧ (B F x = y → B G x = y) :=
  ⟨keep_edge p d r dt rg root hx hy false,keep_edge p d r dt rg root hx hy true⟩

end Qwe.Rauzy.Projection
