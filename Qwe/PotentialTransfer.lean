import Qwe.PotentialOrder
import Qwe.PotentialPrefix

/-!
# Preservation of common prefixes under an internal win

If both heads are internal, every nonempty common prefix contains
the winner in the losing row. That prefix is long enough to contain
the entire rearranged block. Otherwise the losing row's internal
order is unchanged. Signs and gaps are discarded only in these orders.
-/
namespace Qwe.Signed

variable {x y k : Nat} {e f : Row × Row}

private theorem common_block {U V W Z : List Nat} (p : V.Perm W) (le : V.length ≤ k)
    (old : Common U (V ++ Z) k) : Common U (W ++ Z) k := by
  unfold Common at old ⊢
  rw [List.take_append,List.take_of_length_le le] at old
  have le' : W.length ≤ k := p.length_eq ▸ le
  rw [List.take_append,List.take_of_length_le le',← p.length_eq]
  exact old.trans (p.append_right _)

private theorem relocate {u v w : List Nat} (different : y ≠ x) (free : x ∉ v)
    (old : Common (x :: u) (y :: (v ++ x :: w)) k) :
    Common (x :: u) (v ++ y :: x :: w) k ∧
    Common (x :: u) (v ++ x :: y :: w) k := by
  cases k with
  | zero => exact ⟨List.Perm.rfl,List.Perm.rfl⟩
  | succ k =>
    have small : v.length < k := by
      have h := (show ((x :: u).take (k+1)).Perm ((y :: (v ++ x :: w)).take (k+1))
        from old).mem_iff.mp (show x ∈ (x :: u).take (k+1) by simp)
      by_cases le : k ≤ v.length
      · rw [List.take_succ_cons,List.take_append_of_le_length le] at h
        rcases List.mem_cons.mp h with h | h
        · exact False.elim (different h.symm)
        · exact False.elim (free (List.mem_of_mem_take h))
      · omega
    have len : (y :: (v ++ [x])).length ≤ k+1 := by simp; omega
    have p : (y :: (v ++ [x])).Perm (v ++ [y,x]) := List.perm_middle.symm
    have q : (y :: (v ++ [x])).Perm (v ++ [x,y]) :=
      p.trans (List.Perm.append_left _ (.swap _ _ []))
    have h : Common (x :: u) ((y :: (v ++ [x])) ++ w) (k+1) := by simpa
    exact ⟨by simpa using common_block p len h,by simpa using common_block q len h⟩

theorem order_var {b : Bool} {u : Row} (h : internal e x = true) :
    order e ((.var x,b)::u) = x :: order e u := by simp [order,selected,h]

private theorem order_head {a : Token} {u : Row} :
    order e (a::u) = (selected (internal e) a).toList ++ order e u := by
  unfold order
  rw [List.filterMap_cons]
  cases selected (internal e) a <;> rfl

private theorem head_move {y : Token} {u v w : Row} {b c : Bool}
    (hy : y.1 ≠ .var x) (hv : Free x v) (ix : internal e x = true)
    (old : Common (order e ((.var x,b)::u)) (order e (y::(v ++ (.var x,c)::w))) k) :
    Common (order e ((.var x,b)::u)) (order e (v ++ y :: (.var x,c)::w)) k ∧
    Common (order e ((.var x,b)::u)) (order e (v ++ (.var x,c) :: (y.1,!y.2)::w)) k := by
  have eq : selected (internal e) (y.1,!y.2) = selected (internal e) y := by
    obtain ⟨_|_,_⟩ := y <;> rfl
  rw [order_var ix,order_head,order_append,order_var ix] at old
  rw [order_var ix,order_append,order_head,order_var ix,order_append,order_var ix,order_head,eq]
  cases h : selected (internal e) y with
  | none => rw [h] at old; exact ⟨old,old⟩
  | some j =>
    have ne : j ≠ x := by
      obtain ⟨m|_,d⟩ := y
      · simp only [selected] at h
        split at h
        · intro eq
          have g := (Option.some.inj h).trans eq
          exact hy (congrArg Sym.var g)
        · contradiction
      · contradiction
    have free : x ∉ order e v := by
      intro m
      have := (mem_order.mp m).2
      rw [(zero_iff_free _ _).mpr hv] at this
      contradiction
    rw [h] at old
    exact relocate ne free old

theorem Transfer.order_eq (m : Transfer e f) (u : Row) : order f u = order e u := by
  unfold order
  rw [m.internal_eq]

theorem Transfer.order_perm (m : Transfer e f) :
    (order e e.1).Perm (order f f.1) ∧ (order e e.2).Perm (order f f.2) := by
  constructor
  · apply List.perm_iff_count.mpr
    intro x
    rw [count_order,count_order,m.internal_eq,(m.count_eq x).1]
  · apply List.perm_iff_count.mpr
    intro x
    rw [count_order,count_order,m.internal_eq,(m.count_eq x).2]

theorem Transfer.common (m : Transfer e f)
    (h : Common (order e e.1) (order e e.2) k) :
    Common (order f f.1) (order f f.2) k := by
  rw [m.order_eq,m.order_eq]
  induction m with
  | @positive x b y u v w hy hu hv hw =>
    have ix : internal ((.var x,b)::u, y::(v ++ (.var x,b)::w)) x = true := by
      simp [internal,bit] <;> omega
    exact (head_move hy hv ix h).1
  | @negative x b y u v w hy hu hv hw =>
    have ix : internal ((.var x,b)::u, y::(v ++ (.var x,!b)::w)) x = true := by
      simp [internal,bit] <;> omega
    exact (head_move hy hv ix h).2
  | flip m ih =>
    simp only [Prod.fst_swap,Prod.snd_swap,order_swap] at h ⊢
    exact (ih h.symm).symm

theorem Segment.order_perm (m : Segment e f) :
    (order e e.1).Perm (order f f.1) ∧ (order e e.2).Perm (order f f.2) := by
  induction m with
  | refl => exact ⟨.rfl,.rfl⟩
  | cons d _ ih => exact ⟨d.order_perm.1.trans ih.1,d.order_perm.2.trans ih.2⟩

theorem Segment.common (m : Segment e f)
    (h : Common (order e e.1) (order e e.2) k) :
    Common (order f f.1) (order f f.2) k := by
  induction m with
  | refl => exact h
  | cons d _ ih => exact ih (d.common h)

theorem Segment.potential (m : Segment e f) : potential f ≤ potential e :=
  prefixPotential_mono m.order_perm.1.length_eq (fun _ h => m.common h)

theorem Segment.potential_lt (m : Segment e f)
    (bound : k ≤ (order e e.1).length)
    (old : ¬Common (order e e.1) (order e e.2) k)
    (new : Common (order f f.1) (order f f.2) k) : Signed.potential f < Signed.potential e :=
  prefixPotential_strict m.order_perm.1.length_eq (fun _ h => m.common h) bound old new

theorem Transfer.potential (m : Transfer e f) : potential f ≤ potential e :=
  prefixPotential_mono m.order_perm.1.length_eq (fun _ h => m.common h)

theorem Transfer.potential_lt (m : Transfer e f)
    (bound : k ≤ (order e e.1).length)
    (old : ¬Common (order e e.1) (order e e.2) k)
    (new : Common (order f f.1) (order f f.2) k) : Signed.potential f < Signed.potential e :=
  prefixPotential_strict m.order_perm.1.length_eq (fun _ h => m.common h) bound old new

end Qwe.Signed
