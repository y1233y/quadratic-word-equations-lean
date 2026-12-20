import Qwe.PositiveStandard

/-! A label carrying a parallel pair of gaps. Either its successors
coincide or they are the opposite heads. Erasing that label maps a
positive move to one positive move or to the identity. -/
namespace Qwe.Rauzy.Plain
variable {x y k p q : Nat} {u v w z a b c d r s t : Row}

def after (x : Nat) : Row → Option Nat
  | [] => none
  | y::l => if y = x then l.head? else after x l

theorem after_skip (x : Nat) (a b : Row) (miss : x ∉ a) :
    after x (a ++ b) = after x b := by
  induction a with
  | nil => rfl
  | cons i a ih =>
    simp at miss
    simp [after,Ne.symm miss.1,ih miss.2]

theorem after_mem (e : after x u = some y) : x ∈ u ∧ y ∈ u := by
  induction u with
  | nil => simp [after] at e
  | cons i a ih =>
    rw [after] at e
    split at e
    next h =>
      obtain ⟨t,rfl⟩ := List.head?_eq_some_iff.mp e
      simp [h]
    next =>
      exact ⟨List.mem_cons_of_mem _ (ih e).1,List.mem_cons_of_mem _ (ih e).2⟩

theorem after_decompose (e : after x u = some y) : ∃ a b, u = a ++ x :: y :: b := by
  induction u with
  | nil => simp [after] at e
  | cons i a ih =>
    rw [after] at e
    split at e
    next h =>
      obtain ⟨t,rfl⟩ := List.head?_eq_some_iff.mp e
      exact ⟨[],t,by simp [h]⟩
    next =>
      obtain ⟨b,c,rfl⟩ := ih e
      exact ⟨i::b,c,rfl⟩

theorem after_ne (nd : (p::t).Nodup) : after x (p::t) ≠ some p := by
  intro eq
  have miss := (List.nodup_cons.mp nd).1
  rw [after] at eq
  split at eq
  · exact miss (List.mem_of_mem_head? eq)
  · exact miss (after_mem eq).2

def Diagonal (x : Nat) (u v : Row) : Prop :=
  (∃ y, after x u = some y ∧ after x v = some y) ∨
    (after x u = v.head? ∧ after x v = u.head?)

theorem Diagonal.flip (d : Diagonal x u v) : Diagonal x v u := by
  rcases d with ⟨i,l,r⟩ | ⟨l,r⟩
  · exact .inl ⟨i,r,l⟩
  · exact .inr ⟨r,l⟩

theorem rewire (a c : Row) (miss : p ∉ a) (qx : q ≠ x) (nd : (p::c).Nodup) :
    after x (a ++ q::p::c) =
    if after x (a ++ p::c) = some p then some q else after x (a ++ p::c) := by
  induction a with
  | nil =>
    rw [List.nil_append,List.nil_append,ite_eq_right (after_ne nd),after,ite_eq_right qx]
  | cons i a ih =>
    obtain ⟨pi,pa⟩ := not_or.mp (mt List.mem_cons.mpr miss)
    by_cases eq : i = x
    · cases a with
      | nil => simp [after,eq]
      | cons k r =>
        have kp : k ≠ p := fun h => pa (h ▸ List.mem_cons_self)
        simp [after,eq,kp]
    · simpa [after,eq] using ih pa

private theorem step_diag (d : Diagonal x (p::t) (q::(a ++ p::c)))
    (h : Basic (p::t) (q::(a ++ p::c))) :
    Diagonal x (p::t) (a ++ q::p::c) := by
  obtain ⟨nq,nd⟩ := List.nodup_cons.mp h.flip.nodup
  have mq : q ∉ a := fun m => nq (List.mem_append_left _ m)
  have mp : p ∉ a := fun m =>
    (List.nodup_append.mp nd).2.2 _ m _ List.mem_cons_self rfl
  cases a with
  | nil => exact d
  | cons i r =>
    by_cases qx : q = x
    · subst x
      rcases d with ⟨y,l,o⟩ | ⟨l,o⟩
      · simp [after] at o; subst y
        exact .inr ⟨l,by rw [after_skip _ _ _ mq]; simp [after]⟩
      · simp [after] at o
        exact False.elim (mp (o ▸ List.mem_cons_self))
    have rwit := rewire (x := x) (q := q) (i::r) c mp qx (List.nodup_append.mp nd).2.1
    rw [show after x ((i::r) ++ p::c) = after x (q::((i::r) ++ p::c)) by rw [after,ite_eq_right qx]]
      at rwit
    rcases d with ⟨y,l,o⟩ | ⟨l,o⟩
    · have yp : y ≠ p := fun e => after_ne h.nodup (e ▸ l)
      exact .inl ⟨y,l,by rw [rwit,o]; simp [yp]⟩
    · exact .inl ⟨q,l,by rw [rwit,o]; simp⟩

def cut (x : Nat) (u : Row) : Row := u.filter (· != x)

theorem cut_skip (x : Nat) (a : Row) (miss : x ∉ a) : cut x a = a :=
  List.filter_eq_self.mpr fun _ m => bne_iff_ne.mpr (fun eq => miss (eq ▸ m))

theorem Basic.cut (h : Basic u v) (x : Nat) : Basic (Plain.cut x u) (Plain.cut x v) :=
  ⟨h.nodup.filter _,h.perm.filter _⟩

private theorem cross (h : Basic (p::t) (q::(a ++ p::c)))
    (d : Diagonal x (p::t) (q::(a ++ p::c))) :
    Walk 1 (cut x (p::t)) (cut x (q::(a ++ p::c)))
      (cut x (p::t)) (cut x (a ++ q::p::c)) := by
  by_cases qx : q = x
  · simp [cut,qx]; exact .stay
  by_cases px : p = x
  · subst x
    have mp : p ∉ a := fun m =>
      (List.nodup_append.mp (List.nodup_cons.mp h.flip.nodup).2).2.2 _ m _ List.mem_cons_self rfl
    have head : after p (q::(a ++ p::c)) = c.head? := by
      rw [after,ite_eq_right qx,after_skip _ _ _ mp,after,ite_eq_left rfl]
    rcases d with ⟨y,l,o⟩ | ⟨l,o⟩
    · simp only [after] at l
      obtain ⟨r,rfl⟩ := List.head?_eq_some_iff.mp l
      obtain ⟨s,rfl⟩ := List.head?_eq_some_iff.mp (head.symm.trans o)
      have yp : y ≠ p := fun eq => (List.nodup_cons.mp h.nodup).1 (eq ▸ List.mem_cons_self)
      simpa [cut,qx,yp] using Walk.top y (cut p r) [q] (cut p a) (cut p s)
    · have miss := (List.nodup_cons.mp (List.nodup_append.mp
        (List.nodup_cons.mp h.flip.nodup).2).2.1).1
      exact False.elim (miss (List.mem_of_mem_head? (head.symm.trans o)))
  simpa [cut,qx,px] using Walk.top p (cut x t) [q] (cut x a) (cut x c)

theorem Slides.contract (p : Slides k u v w z) (h : Basic u v) (d : Diagonal x u v) :
    Diagonal x w z ∧ Walk k (cut x u) (cut x v) (cut x w) (cut x z) := by
  induction p with
  | nil => exact ⟨d,.stay⟩
  | top m _ ih =>
    have h' := h.move .rfl m.perm
    cases m with
    | take ne =>
      obtain ⟨e,r⟩ := ih h' (step_diag d h)
      exact ⟨e,((cross h d).join r).mono (by omega)⟩
  | bottom m _ ih =>
    have h' := h.move m.perm .rfl
    cases m with
    | take ne =>
      obtain ⟨e,r⟩ := ih h' (step_diag d.flip h.flip).flip
      exact ⟨e,((cross h.flip d.flip).flip.join r).mono (by omega)⟩

end Qwe.Rauzy.Plain
