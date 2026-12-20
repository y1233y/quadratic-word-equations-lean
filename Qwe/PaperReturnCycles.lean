import Qwe.PaperCycleWalk
import Qwe.SevenCount
import Qwe.ReturnCode

/-! §11.3. The full fifteen-name pair NBkjiFGHedcoMAl.
The ten walks below list all thirty points of the two matchings.
After contracting the top edges they are (1,14,12), (2,15,11),
(5,8) and seven loops, up to the choice of traversal direction. -/
namespace Qwe.Rauzy.Return.Paper
open Diagram Marked CycleWalk

def row15 : Local.Row := [14,2,-11,-10,-9,6,7,8,-5,-4,-3,-15,13,1,-12]
def fifteen := Finite.state row15

theorem proper : Proper fifteen :=
  ⟨by unfold Valid; decide +kernel,
    ⟨1,14,[2,3,4,5,6,7,8,9,10,11,12,13,14,15],
      [2,11,10,9,6,7,8,5,4,3,15,13,1,12],rfl,rfl,by decide⟩,
    Finite.irred (by decide +kernel)⟩

private def pin : Place := Diagram.place (1,false) (14,false)
private def graph : Frame := ⟨none, gaps pin none fifteen.1, gaps pin none fifteen.2⟩
private theorem display : Displays graph pin fifteen := ⟨rfl,.refl _,.refl _⟩

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

private theorem regular : Regular graph := by
  constructor
  · decide +kernel
  · decide +kernel
  · decide +kernel

private def out (i : Nat) : Point := some (i,true)
private def inn (i : Nat) : Point := some (i,false)
private def walks : List (Point × List Point) :=
  [(out 1,[inn 2,out 14,inn 15,inn 13,out 12]),
   (out 2,[inn 3,out 15,none,inn 12,out 11]),
   (out 5,[inn 6,inn 9,out 8]),
   (out 3,[inn 4]),(out 4,[inn 5]),(out 6,[inn 7]),(out 7,[inn 8]),
   (out 9,[inn 10]),(out 10,[inn 11]),(out 13,[inn 1])]
private def roots := walks.map Prod.fst

private theorem upper : (classes graph).length ≤ 10 := by
  classical
  have good : walks.all (fun w => follows graph w.1 w.2) = true := by decide +kernel
  have cover : graph.points.all (fun i => (walks.flatMap fun w => w.1 :: w.2).contains i)
      = true := by decide +kernel
  have sub : classes graph ⊆ roots.map (Connected graph) := by
    intro c hc
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp (List.mem_eraseDups.mp hc)
    obtain ⟨⟨z,l⟩,m,h⟩ := List.mem_flatMap.mp (List.contains_iff_mem.mp
      (List.all_eq_true.mp cover _ hx))
    exact List.mem_map.mpr ⟨z,List.mem_map_of_mem m,(same_class _ _).mpr
      (reached (List.all_eq_true.mp good _ m) h)⟩
  simpa only [List.length_map,show roots.length = 10 from rfl] using
    (Seven.classes_nodup graph).length_le_of_subset sub

private def color (x : Point) := walks.findIdx fun w => (w.1 :: w.2).contains x
private theorem constant {x y : Point} (h : Connected graph x y) : color x = color y := by
  have pass : (endpoints (graph.top ++ graph.bottom)).all
      (fun e => color e.1 == color e.2) = true := by decide +kernel
  induction h with
  | self => rfl
  | edge e => exact beq_iff_eq.mp (List.all_eq_true.mp pass _ (List.mem_map_of_mem e))
  | symm _ ih => exact ih.symm
  | trans _ _ ha hb => exact ha.trans hb

private theorem lower : 10 ≤ (classes graph).length := by
  have distinct : (roots.map color).Nodup := by decide +kernel
  have incl : roots.all graph.points.contains = true := by decide +kernel
  have nd : (roots.map (Connected graph)).Nodup := by
    rw [List.nodup_iff_pairwise_ne,List.pairwise_map] at distinct ⊢
    exact distinct.imp fun h e => h (constant ((same_class _ _).mp e))
  have sub : roots.map (Connected graph) ⊆ classes graph := by
    intro c hc
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hc
    exact classes_mem x (List.contains_iff_mem.mp (List.all_eq_true.mp incl x hx))
  simpa only [List.length_map,show roots.length = 10 from rfl] using nd.length_le_of_subset sub

theorem ten : cycles fifteen = 10 := by
  rw [Seven.count_classes proper display regular]
  exact Nat.le_antisymm upper lower

theorem five : mu fifteen = 5 := by
  rw [mu_eq proper.1 proper.2.1,ten]
  rfl

end Qwe.Rauzy.Return.Paper
