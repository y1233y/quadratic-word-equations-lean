import Qwe.PaperEightStates

/-! Replace the sixteen canonical tags by the actual directed
labels of an arbitrary numbered eight-name display. -/
namespace Qwe.Rauzy.EightPairs.Panel
open Diagram

variable {G : Frame} {k : Nat} {z : Nat → Point} {m : Place} {s : State}

theorem points (k : Nat) : (frame k).points = (List.range 16).map point := by
  simp [Frame.points,frame,arc,both,next,show 1 ≠ 2*k by omega,show 3 ≠ 2*k by omega,
    show 5 ≠ 2*k by omega,show 7 ≠ 2*k by omega,show 9 ≠ 2*k by omega,
    show 11 ≠ 2*k by omega,show 13 ≠ 2*k by omega,show 15 ≠ 2*k by omega]
  rfl

theorem regular (k : Nat) (lo : 2 ≤ k) (hi : k ≤ 8) : Regular (frame k) := by
  have : k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 := by omega
  rcases this with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> constructor <;> decide +kernel

private def liftPoint (z : Nat → Point) (p : Point) := z (p.getD (0,false)).1

def words (G : Frame) (z : Nat → Point) : Expansion :=
  Expansion.labels fun i => ⟨Diagram.label (G.row (decide (i % 2 = 1))) (z i),[]⟩

private theorem no_hidden (G : Frame) (z : Nat → Point) (g : Signed.Row) :
    ((words G z).fill g).hidden = [] := by
  rcases g with _|⟨⟨_|_,b⟩,_|_⟩ <;> first | rfl | cases b <;> rfl

private def changeGap (G : Frame) (z : Nat → Point) (c : Cell) : Cell :=
  {c with gap := ((words G z).fill c.gap).first}

private def changeArc (G : Frame) (z : Nat → Point) (e : Arc) : Arc :=
  (liftPoint z e.1,liftPoint z e.2.1,((words G z).fill e.2.2).first)

private theorem expanded (G : Frame) (z : Nat → Point) (u : Row) :
    expandRow (words G z) u = u.map (changeGap G z) := by
  induction u with
  | nil => rfl
  | cons c u ih => simp [enlarge,no_hidden,ih,changeGap]

def relocate (z : Nat → Point) (m : Place) : Place := fun i b => liftPoint z (m i b)

private theorem start (G : Frame) (z : Nat → Point) (m : Place) (r : Point) (u : Row) :
    initial (relocate z m) (liftPoint z r) (u.map (changeGap G z)) =
      liftPoint z (initial m r u) := by cases u <;> rfl

private theorem arcs (G : Frame) (z : Nat → Point) (m : Place) (r : Point) (u : Row) :
    gaps (relocate z m) (liftPoint z r) (u.map (changeGap G z)) =
      (gaps m r u).map (changeArc G z) := by
  induction u with
  | nil => rfl
  | cons c u ih =>
    rw [List.map_cons,gaps,gaps,start,ih,List.map_append]
    simp only [both,List.map_cons,List.map_nil,changeGap,changeArc,(words G z).reverse]
    rw [Contents.rev,no_hidden]
    rfl

private theorem step (coord : EightPairs.Coordinates G 8 k z) (i : Nat) (lt : i < 16) :
    partner (endpoints (G.row (decide (i % 2 = 1)))) (z i) = z (next k i) := by
  by_cases even : i % 2 = 0
  · have side : decide (i % 2 = 1) = false := by simp [even]
    rw [side]
    have eq : EightPairs.T i = next k i := by
      simp [EightPairs.T,even,next,show i+1 ≠ 2*k by omega,show i+1 ≠ 16 by omega]
    rw [←eq]
    exact coord.top i lt
  · have side : decide (i % 2 = 1) = true := decide_eq_true (by omega)
    rw [side]
    have eq : EightPairs.lower 8 k i = next k i := by
      simp [EightPairs.lower,even,next,show i+1 = 16 ↔ i = 15 by omega]
    rw [←eq]
    exact coord.bottom i lt

private theorem edge_mem (reg : Regular G) (rev : Reversible G)
    (coord : EightPairs.Coordinates G 8 k z) (i : Nat) (lt : i < 16) :
    (arc k i).map (changeArc G z) ⊆ G.row (decide (i % 2 = 1)) := by
  let side := decide (i % 2 = 1)
  obtain ⟨⟨a,b,g⟩,mem,eq⟩ := List.mem_map.mp ((reg.row_support side).mem_iff.mpr (coord.mem lt))
  change a = z i at eq
  subst a
  have hit := Splice.partner_of_mem (reg.row_nodup side) mem
  have eq : b = z (next k i) := hit.symm.trans (step coord i lt)
  rw [eq] at mem
  have fwd : (z i,z (next k i),Diagram.label (G.row side) (z i)) ∈ G.row side := by
    rw [get_label (reg.row_nodup side) mem]
    exact mem
  intro e he
  rcases List.mem_cons.mp he with rfl|he
  · exact fwd
  · rw [List.mem_singleton.mp he]
    exact rev side fwd

private theorem subset_row (reg : Regular G) (rev : Reversible G)
    (coord : EightPairs.Coordinates G 8 k z) (s : Bool) :
    ((frame k).row s).map (changeArc G z) ⊆ G.row s := by
  let ids := if s then [1,3,5,7,9,11,13,15] else [0,2,4,6,8,10,12,14]
  have eq : (frame k).row s = ids.flatMap (arc k) := by cases s <;> rfl
  rw [eq]
  intro a ha
  obtain ⟨e,he,rfl⟩ := List.mem_map.mp ha
  obtain ⟨i,hi,h⟩ := List.mem_flatMap.mp he
  have valid : i < 16 ∧ decide (i % 2 = 1) = s := by
    cases s <;> simp [ids] at hi <;> rcases hi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  rw [←valid.2]
  exact edge_mem reg rev coord i valid.1 (List.mem_map_of_mem h)

/-- On a regular row the first endpoint fixes the entire directed arc. -/
private theorem perm_of_sources {u v : List Arc} (nd : (v.map Prod.fst).Nodup)
    (sub : u ⊆ v) (src : (u.map Prod.fst).Perm (v.map Prod.fst)) : u.Perm v := by
  let f := fun a => (a,partner (endpoints v) a,Diagram.label v a)
  have recovers (l : List Arc) (h : l ⊆ v) : (l.map Prod.fst).map f = l := by
    rw [List.map_map]
    refine (List.map_congr_left ?_).trans (List.map_id l)
    rintro ⟨a,b,g⟩ mem
    exact Prod.ext rfl (Prod.ext (Splice.partner_of_mem nd (h mem)) (get_label nd (h mem)))
  have p := src.map f
  rw [recovers u sub,recovers v (fun _ h => h)] at p
  exact p

private theorem row_perm (lo : 2 ≤ k) (hi : k ≤ 8) (reg : Regular G) (rev : Reversible G)
    (coord : EightPairs.Coordinates G 8 k z) (s : Bool) :
    (((frame k).row s).map (changeArc G z)).Perm (G.row s) := by
  apply perm_of_sources (reg.row_nodup s) (subset_row reg rev coord s)
  have p := ((regular k lo hi).row_support s).map (liftPoint z)
  rw [points,List.map_map] at p
  rw [List.map_map]
  rw [List.map_map] at p
  exact p.trans (coord.points.trans (reg.row_support s).symm)


theorem transport (lo : 2 ≤ k) (hi : k ≤ 8) (reg : Regular G) (rev : Reversible G)
    (coord : Coordinates G 8 k z) (d : Displays (frame k) m s) :
    Displays G (relocate z m) (expandState (words G z) s) := by
  have root : G.root = liftPoint z (frame k).root := coord.root.symm
  constructor
  · rw [root]
    simp only [expandState,expanded,start,d.meet]
  · rw [root]
    simp only [expandState,expanded,arcs]
    exact (d.top.map _).trans (row_perm lo hi reg rev coord false)
  · rw [root]
    simp only [expandState,expanded,arcs]
    exact (d.bottom.map _).trans (row_perm lo hi reg rev coord true)

theorem unchanged (G : Frame) (z : Nat → Point) (s : State) :
    blank s = blank (expandState (words G z) s) := by
  simp only [blank,expandState,expanded,List.map_map]
  rfl

theorem erased (G : Frame) (z : Nat → Point) (s : State) (i : Nat) :
    blank (Seven.eraseOne s i) = blank (Seven.eraseOne (expandState (words G z) s) i) := by
  simp only [Seven.eraseOne,restrictTo,blank,expandState,expanded,List.filter_map,List.map_map]
  rfl

theorem positions (G : Frame) (z : Nat → Point) (s : State) (i : Nat)
    (o : Select.Other s i) : Select.Other (expandState (words G z) s) i := by
  simpa only [Select.Other,Select.Mem,Select.X,Select.Y,names,expandState,expanded,
    List.map_map,Function.comp_def,changeGap] using o

end Qwe.Rauzy.EightPairs.Panel
