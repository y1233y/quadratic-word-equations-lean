import Qwe.SevenReads

/-! A reversal-invariant index occurs twice in the directed arc list
for each occurrence in the row. Consequently the common diagram
determines the whole multiset of indices, even with repetitions. -/
namespace Qwe.Rauzy.Seven
open Diagram Parity
variable {s t u : State} {l r : Tag}

private theorem double_count (st : Parity.Stable l) (m : Place) (z : Point)
    (i : Nat) (w : Row) :
    ((gaps m z w).map (fun e => l e.2.2)).count i = 2 * (tags l w).count i := by
  induction w with
  | nil => rfl
  | cons x w ih =>
    rw [gaps,List.map_append,List.count_append,ih]
    simp only [both,List.map_cons,List.map_nil,List.count_cons,List.count_nil,st _,tags]
    omega

private theorem indices_perm {m n : Place} {z : Point} {v w : Row}
    (st : Parity.Stable l) (p : (gaps m z v).Perm (gaps n z w)) :
    (tags l v).Perm (tags l w) := by
  apply List.perm_iff_count.mpr
  intro i
  have e := (p.map (fun e => l e.2.2)).count_eq i
  rw [double_count st,double_count st] at e
  omega

theorem Shared.transport (h : Shared s t) (st : Parity.Stable l) (st' : Parity.Stable r) :
    Parity.Transport l r s t := by
  obtain ⟨_,_,_,_,d,e⟩ := h
  exact ⟨indices_perm st (d.top.trans e.top.symm),
    indices_perm st' (d.bottom.trans e.bottom.symm)⟩

theorem Shared.unique (h : Shared s t) (st : Parity.Stable l) (st' : Parity.Stable r)
    (a : Parity.Unique l r s) : Parity.Unique l r t :=
  ⟨(h.transport st st').top.nodup a.1,(h.transport st st').bottom.nodup a.2⟩

theorem Shared.pair (h : Shared s t) (v : Proper s) (w : Proper t)
    (st : Parity.Stable l) (st' : Parity.Stable r) (a : Parity.Unique l r s) :
    PairOn l r s t :=
  ⟨v,w,st,st',a,h.unique st st' a,h⟩

theorem Shared.extend (h : Shared s t) (p : PairOn l r s u) (w : Proper t) :
    PairOn l r s t :=
  h.pair p.first w p.stable p.stable' p.left

end Qwe.Rauzy.Seven
