import Qwe.PositiveDiagonal

/-! Slot invariant for a positive pair. A slot consists of the two
predecessors of a common internal name, or the two predecessors of
the opposite heads. -/
namespace Qwe.Rauzy.Plain
variable {x y k p q i j l : Nat} {u v w z a b c d r s t : Row}

def Slot (u v : Row) (i j : Nat) : Prop :=
  (∃ y, after i u = some y ∧ after j v = some y) ∨
    (after i u = v.head? ∧ after j v = u.head?)

theorem Slot.flip (d : Slot u v i j) : Slot v u j i := by
  rcases d with ⟨y,l,r⟩ | ⟨l,r⟩
  · exact .inl ⟨y,r,l⟩
  · exact .inr ⟨r,l⟩

private theorem step_slot (d : Slot (p::t) (q::(a ++ p::c)) i x)
    (h : Basic (p::t) (q::(a ++ p::c))) :
    Slot (p::t) (a ++ q::p::c) i x := by
  obtain ⟨nq,nd⟩ := List.nodup_cons.mp h.flip.nodup
  have mq : q ∉ a := fun m => nq (List.mem_append_left _ m)
  have mp : p ∉ a := fun m =>
    (List.nodup_append.mp nd).2.2 _ m _ List.mem_cons_self rfl
  cases a with
  | nil => exact d
  | cons k r =>
    by_cases qx : q = x
    · subst x
      rcases d with ⟨y,l,o⟩ | ⟨l,o⟩
      · simp [after] at o; subst y
        exact .inr ⟨l,by rw [after_skip _ _ _ mq]; simp [after]⟩
      · simp [after] at o
        exact False.elim (mp (o ▸ List.mem_cons_self))
    have rwit := rewire (x := x) (q := q) (k::r) c mp qx (List.nodup_append.mp nd).2.1
    rw [show after x ((k::r) ++ p::c) = after x (q::((k::r) ++ p::c)) by rw [after,ite_eq_right qx]]
      at rwit
    rcases d with ⟨y,l,o⟩ | ⟨l,o⟩
    · have yp : y ≠ p := fun e => after_ne h.nodup (e ▸ l)
      exact .inl ⟨y,l,by rw [rwit,o]; simp [yp]⟩
    · exact .inl ⟨q,l,by rw [rwit,o]; simp⟩

theorem Slides.slot (path : Slides k u v w z) (h : Basic u v) (d : Slot u v i j) :
    Slot w z i j := by
  induction path with
  | nil => exact d
  | top m _ ih =>
    have h' := h.move .rfl m.perm
    cases m; exact ih h' (step_slot d h)
  | bottom m _ ih =>
    have h' := h.move m.perm .rfl
    cases m; exact ih h' (step_slot d.flip h.flip).flip

theorem Walk.slot (path : Walk k u v w z) (h : Basic u v) :
    Slot u v i j ↔ Slot w z i j := by
  obtain ⟨_,_,p⟩ := path.slides h
  obtain ⟨_,_,r⟩ := path.rev.slides (path.basic h)
  exact ⟨p.slot h,r.slot (path.basic h)⟩

theorem after_unique (nd : u.Nodup) (e : after i u = some x) (f : after j u = some x) : i = j := by
  induction u with
  | nil => contradiction
  | cons k u ih =>
    have n := (List.nodup_cons.mp nd).2
    rw [after] at e f
    split at e <;> split at f
    · exact ‹k = i›.symm.trans ‹k = j›
    · obtain ⟨_,rfl⟩ := List.head?_eq_some_iff.mp e
      exact False.elim (after_ne n f)
    · obtain ⟨_,rfl⟩ := List.head?_eq_some_iff.mp f
      exact False.elim (after_ne n e)
    · exact ih n e f

theorem Slot.unique (h : Basic (p::u) (q::v)) (e : Slot (p::u) (q::v) i j)
    (f : Slot (p::u) (q::v) i l) : j = l := by
  rcases e with ⟨y,ey,ej⟩ | ⟨ey,ej⟩ <;> rcases f with ⟨x,fx,fl⟩ | ⟨fx,fl⟩
  · have eq := ey.symm.trans fx
    cases eq; exact after_unique h.flip.nodup ej fl
  · have eq : some y = some q := ey.symm.trans fx
    cases eq; exact False.elim (after_ne h.flip.nodup ej)
  · have eq : some x = some q := fx.symm.trans ey
    cases eq; exact False.elim (after_ne h.flip.nodup fl)
  · exact after_unique h.flip.nodup ej fl

theorem predecessor (m : y ∈ u) (nd : (p::u).Nodup) : ∃ i, after i (p::u) = some y := by
  induction u generalizing p with
  | nil => contradiction
  | cons k t ih =>
    rcases List.mem_cons.mp m with rfl | m
    · exact ⟨p,by simp [after]⟩
    obtain ⟨i,e⟩ := ih m (List.nodup_cons.mp nd).2
    have ne : p ≠ i := fun h => (List.nodup_cons.mp nd).1 (h.symm ▸ (after_mem e).1)
    exact ⟨i,by rwa [after,ite_eq_right ne]⟩

theorem start_slot (h : Basic (p::y::(a ++ [q])) (q::(b ++ [p]))) :
    ∃ j, Slot (p::y::(a ++ [q])) (q::(b ++ [p])) p j := by
  have ne : y ≠ q := fun e =>
    (List.nodup_cons.mp (List.nodup_cons.mp h.nodup).2).1 (by simp [e])
  have m := h.perm.mem_iff.mp (List.mem_cons_of_mem _ List.mem_cons_self)
  obtain ⟨j,hj⟩ := predecessor ((List.mem_cons.mp m).resolve_left ne) h.flip.nodup
  exact ⟨j,.inl ⟨y,by simp [after],hj⟩⟩

theorem Slot.head (h : Basic (p::y::(a ++ [q])) (q::(b ++ [p])))
    (e : Slot (p::y::(a ++ [q])) (q::(b ++ [p])) p j) :
    after j (q::(b ++ [p])) = some y := by
  rcases e with ⟨i,l,r⟩ | ⟨l,r⟩
  · simp [after] at l; rwa [l]
  · simp [after] at l
    exact False.elim ((List.nodup_cons.mp (List.nodup_cons.mp h.nodup).2).1 (by simp [l]))

end Qwe.Rauzy.Plain
