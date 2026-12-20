import Qwe.NearCut
import Qwe.NearParallel

/-! Section 14.1. List normalization uses a common enumeration at
the original frame. The terminal-variable exchanges collapse to a
rotation with the bottom head winning. -/
namespace Qwe.Rauzy.Near
open Chains Distribution Diagram Marked Markers

variable {root : State} {F : Frame}

theorem core_regular {M : Kit} {L : List Nat} (r : Regular (M.insert F L)) : Regular F := by
  induction L with
  | nil => exact r
  | cons i L ih =>
    change Regular (Merge.extend (M.insert F L) (M.pin i false) (M.pin i true)
      (M.top i) (M.bottom i)) at r
    exact ih (Merge.regular r)

theorem core_np (r : Regular (Cuts.core F)) :
    ∀ x ∈ (Cuts.core F).points, T (Cuts.core F) x ≠ B (Cuts.core F) x := by
  intro x hx
  have h : x ∈ F.points.filter (freePoint F) := by
    simpa [Frame.points,Cuts.core,Cuts.read,List.map_map,Function.comp_def] using hx
  have up := Splice.partner_of_mem r.top (List.mem_map_of_mem (f := Cuts.read F false) h)
  have dn := Splice.partner_of_mem r.bottom (List.mem_map_of_mem (f := Cuts.read F true) h)
  change T (Cuts.core F) x = T F x at up
  change B (Cuts.core F) x = B F x at dn
  rw [up,dn]
  exact bne_iff_ne.mp (List.mem_filter.mp h).2

end Qwe.Rauzy.Near
