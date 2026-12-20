import Qwe.Matching
import Qwe.MatchingBack
import Qwe.AssemblyClaims

/-!
# A single labeled frame throughout a linked component

A forward step transports a display by the formula. For a reverse
traversal of a link, `path_back` recovers the previous placement.
Only displays are transported in both directions.
-/
namespace Qwe.Rauzy

open Diagram

variable {s t : State} {F : Frame} {m : Place}

theorem Cost.displays {k : Nat} (c : Cost k s t) (v : Valid s) :
    (∃ m, Displays F m s) ↔ ∃ n, Displays F n t := by
  obtain ⟨as,u,p,e,_⟩ := c
  constructor
  · rintro ⟨m,h⟩
    obtain ⟨_,d,_⟩ := path_formula h v p
    exact d.equivalent e
  · rintro ⟨n,h⟩
    obtain ⟨_,d⟩ := h.equivalent e.symm
    exact path_back d v p

theorem Linked.displays (link : Linked s t) :
    (∃ m, Displays F m s) ↔ ∃ n, Displays F n t := by
  induction link with
  | refl => exact Iff.rfl
  | edge a _ c => exact c.displays a.1
  | symm _ ih => exact ih.symm
  | trans _ _ ih jh => exact ih.trans jh

theorem Linked.fixed (link : Linked s t) (h : Displays F m s) :
    ∃ n, Displays F n t := link.displays.mp ⟨m,h⟩

theorem component_frame (v : Valid s) (d : Distinct s) :
    ∃ F, Regular F ∧ F.points.length = 2 * s.1.length ∧
      ∀ t, Linked s t → ∃ n, Displays F n t := by
  obtain ⟨F,m,r,h,len⟩ := display_exists v d
  exact ⟨F,r,by simpa [Frame.points],fun t link => link.fixed h⟩

end Qwe.Rauzy
