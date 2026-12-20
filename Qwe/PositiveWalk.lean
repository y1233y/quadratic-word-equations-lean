import Qwe.PositiveWord

/-! Positive paths counted in runs. A rotation of any prefix before the
winner, by any amount, costs at most one run. This relation is symmetric. -/
namespace Qwe.Rauzy.Plain
abbrev Row := List Nat

structure Basic (u v : Row) : Prop where
  nodup : u.Nodup
  perm : u.Perm v

variable {x y i j k : Nat} {u v w z a b c d r s t : Row}

theorem Basic.flip (h : Basic u v) : Basic v u := ⟨h.perm.nodup h.nodup,h.perm.symm⟩
theorem Basic.move (h : Basic u v) (p : u.Perm w) (q : v.Perm z) : Basic w z :=
  ⟨p.nodup h.nodup, p.symm.trans (h.perm.trans q)⟩

inductive Walk : Nat → Row → Row → Row → Row → Prop where
  | stay {k : Nat} {u v : Row} : Walk k u v u v
  | top (x : Nat) (t a b c : Row) : Walk 1 (x::t) (a ++ b ++ x::c) (x::t) (b ++ a ++ x::c)
  | bottom (x : Nat) (t a b c : Row) : Walk 1 (a ++ b ++ x::c) (x::t) (b ++ a ++ x::c) (x::t)
  | join {i j : Nat} {u v w z a b : Row} : Walk i u v w z → Walk j w z a b → Walk (i+j) u v a b

theorem Walk.mono (p : Walk i u v w z) (h : i ≤ j) : Walk j u v w z := by
  have q := p.join (Walk.stay (k := j-i))
  rwa [Nat.add_sub_of_le h] at q

theorem Walk.rev (p : Walk i u v w z) : Walk i w z u v := by
  induction p with
  | stay => exact .stay
  | top => exact .top ..
  | bottom => exact .bottom ..
  | join _ _ a b => rw [Nat.add_comm]; exact b.join a

theorem Walk.flip (p : Walk i u v w z) : Walk i v u z w := by
  induction p with
  | stay => exact .stay
  | top => exact .bottom ..
  | bottom => exact .top ..
  | join _ _ a b => exact a.join b

theorem Walk.perm (p : Walk i u v w z) : u.Perm w ∧ v.Perm z := by
  induction p with
  | stay => exact ⟨.rfl,.rfl⟩
  | top => exact ⟨.rfl,List.perm_append_comm.append_right _⟩
  | bottom => exact ⟨List.perm_append_comm.append_right _,.rfl⟩
  | join _ _ a b => exact ⟨a.1.trans b.1,a.2.trans b.2⟩

theorem Walk.basic (p : Walk i u v w z) (h : Basic u v) : Basic w z :=
  h.move p.perm.1 p.perm.2

theorem Slides.walk (p : Slides k u v w z) : Walk k u v w z := by
  induction p with
  | nil => exact .stay
  | @top x u v r w z k h _ ih =>
    cases h with
    | @take y a c n =>
      rw [Nat.add_comm]
      exact (show Walk 1 (x::u) (y::(a ++ x::c)) (x::u) (a ++ y::x::c) from
        by simpa using Walk.top x u [y] a c).join ih
  | @bottom x u v r w z k h _ ih =>
    cases h with
    | @take y a c n =>
      rw [Nat.add_comm]
      exact (show Walk 1 (y::(a ++ x::c)) (x::v) (a ++ y::x::c) (x::v) from
        by simpa using Walk.bottom x v [y] a c).join ih

theorem Slides.trans (p : Slides i u v w z) (q : Slides j w z a b) :
    Slides (i+j) u v a b := by
  induction p with
  | nil => rwa [Nat.zero_add]
  | top m _ ih => rw [Nat.succ_add]; exact .top m (ih q)
  | bottom m _ ih => rw [Nat.succ_add]; exact .bottom m (ih q)

theorem Slides.flip (p : Slides i u v w z) : Slides i v u z w := by
  induction p with
  | nil => exact .nil ..
  | top m _ ih => exact .bottom m ih
  | bottom m _ ih => exact .top m ih

theorem slides_rotate (x : Nat) (t a b c : Row) (miss : x ∉ a) :
    Slides a.length (x::t) (a ++ b ++ x::c) (x::t) (b ++ a ++ x::c) := by
  induction a generalizing b with
  | nil => simpa using Slides.nil (x::t) (b ++ x::c)
  | cons y a ih =>
    have ne : x ≠ y := fun eq => miss (eq ▸ List.mem_cons_self)
    have next := ih (b ++ [y]) (fun h => miss (List.mem_cons_of_mem _ h))
    apply Slides.top (Shift.take ne)
    simpa using next

theorem Walk.slides (p : Walk k u v w z) (h : Basic u v) :
    ∃ j ≤ k * u.length, Slides j u v w z := by
  induction p with
  | stay => exact ⟨0,Nat.zero_le _,.nil ..⟩
  | top x t a b c =>
    have miss : x ∉ a := fun m => (List.nodup_append.mp h.flip.nodup).2.2 x
      (List.mem_append_left _ m) _ List.mem_cons_self rfl
    exact ⟨a.length, by rw [h.perm.length_eq]; simp, slides_rotate x t a b c miss⟩
  | bottom x t a b c =>
    have miss : x ∉ a := fun m => (List.nodup_append.mp h.nodup).2.2 x
      (List.mem_append_left _ m) _ List.mem_cons_self rfl
    exact ⟨a.length, by simp,(slides_rotate x t a b c miss).flip⟩
  | join e f l r =>
    obtain ⟨i,le,a⟩ := l h
    obtain ⟨j,lt,b⟩ := r (e.basic h)
    rw [←e.perm.1.length_eq] at lt
    exact ⟨_,by rw [Nat.add_mul]; exact Nat.add_le_add le lt,a.trans b⟩

def StdForm (u v : Row) := ∃ x y a b, u = x :: (a ++ [y]) ∧ v = y :: (b ++ [x])

private theorem preserve {p q : Row} (n : NoSplit (x::t) (p ++ x::c))
    (perm : p.Perm q) (nd : (q ++ x::c).Nodup) :
    NoSplit (x::t) (q ++ x::c) := by
  intro a b d e left right same non
  have mx : x ∈ a := by
    obtain ⟨i,a,rfl⟩ := List.exists_cons_of_ne_nil non
    have eq := (List.cons.inj left).1
    exact eq ▸ List.mem_cons_self
  have hit := same.mem_iff.mp mx
  have more : q.length ≤ b.length := by
    apply Nat.le_of_not_gt
    intro h
    have eq : b = q.take b.length := by
      rw [←List.take_append_of_le_length (Nat.le_of_lt h),right,List.take_left]
    exact (List.nodup_append.mp nd).2.2 x
      (List.take_subset _ _ (eq ▸ hit)) _ List.mem_cons_self rfl
  have cut := congrArg (fun r : Row => r.take b.length) right
  simp [List.take_append,List.take_of_length_le more] at cut
  have aft : (p ++ x::c) = (p ++ (x::c).take (b.length - q.length)) ++ e := by
    have eq : x::c = (x::c).take (b.length-q.length) ++ e := by

      have ex := congrArg (fun r : Row => r.drop b.length) right
      simp [List.drop_append,List.drop_eq_nil_of_le more] at ex
      rw [←ex,List.take_append_drop]
    exact (congrArg (p ++ ·) eq).trans (List.append_assoc ..).symm
  apply n _ _ _ _ left aft _ non
  apply same.trans
  exact (show b.Perm (q ++ (x::c).take (b.length-q.length)) by rw [cut]).trans
    (perm.symm.append_right _)

theorem NoSplit.flip (n : NoSplit u v) (h : Basic u v) : NoSplit v u := by
  intro a b c d eq e perm non
  have z := n b a d c e eq perm.symm (fun t => non (by subst b; exact perm.eq_nil))
  have q := h.perm.length_eq
  rw [eq,e,z,List.length_append,List.length_append,perm.length_eq] at q
  simp at q; exact q

theorem Walk.ns (p : Walk k u v w z) (h : Basic u v) (n : NoSplit u v) : NoSplit w z := by
  induction p with
  | stay => exact n
  | top x t a b c => exact preserve n List.perm_append_comm (List.perm_append_comm.append_right _ |>.nodup h.flip.nodup)
  | bottom x t a b c =>
    have hp := Walk.bottom x t a b c
    exact NoSplit.flip (preserve (NoSplit.flip n h) List.perm_append_comm (hp.basic h).nodup)
      (hp.basic h).flip
  | join e _ l r => exact r (e.basic h) (l h n)

end Qwe.Rauzy.Plain
