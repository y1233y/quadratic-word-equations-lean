import Qwe.SevenReinsert
import Qwe.SevenUnique
import Qwe.SevenUnfuse

/-! A reinserted name is internal, so it can be removed again.
Uniqueness of the reduced gap indices then follows from uniqueness
on the expansion and the common spliced diagram. -/
namespace Qwe.Rauzy.Seven.Fuse
open Diagram Select Parity
variable {F G : Frame} {D : Expansion} {x y : Point} {i : Nat}
    {m : Place} {t : State} {l l' : Tag}

theorem Cut.other (p : Cut F x y i G D) (d : Displays G m t)
    (v : Proper t) (h : i ∉ names t.1) : Other (expandState D t) i := by
  have e := Promote.Emb.expand v (p.valid d v.1 h)
  refine ⟨(p.occurrences d).1.mem_iff.mpr List.mem_cons_self,?_,?_⟩
  · rw [e.x]
    exact fun eq => h (eq.symm ▸ x_mem v)
  · rw [e.y]
    exact fun eq => h (eq.symm ▸ y_mem v)

theorem Cut.unique_small (p : Cut F x y i G D) (r : Regular F) (d : Displays G m t)
    (v : Proper t) (h : i ∉ names t.1) (a : m i false = x) (b : m i true = y)
    (w : Proper (expandState D t)) (sl : Parity.Stable l) (sr : Parity.Stable l')
    (u : Parity.Unique l l' (expandState D t)) : Parity.Unique (tag l) (tag l') t := by
  obtain ⟨s,_,_,q,f,z,_⟩ := project w (p.expand_display d a b) u (p.other d v h)
  rw [a,b] at q
  have shared : Shared s t := ⟨G,m,m,p.regular r,(p.transport q r f).2,d⟩
  exact shared.unique (stable sl) (stable sr) z

end Qwe.Rauzy.Seven.Fuse
