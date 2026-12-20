import Qwe.PositiveExceptional

/-! A clean standard form without the two disjoint inversion edges
of Appendix B must be one of the two exceptional families. -/
namespace Qwe.Rauzy.Plain
namespace Pattern
variable {x y z t p q : Nat} {a b c d : Row}

def Same (a b : Row) (x y : Nat) := a.idxOf x < a.idxOf y ↔ b.idxOf x < b.idxOf y
def Busy (a b : Row) (x : Nat) := ∃ w ∈ a, ¬Same a b x w

/-- With p and q as heads, this is the six-name pattern of Appendix B. -/
def Six (a b : Row) := ∃ x ∈ a, Busy a b x ∧
  ∃ y ∈ a, ∃ z ∈ a, Same a b x y ∧ Same a b x z ∧ ¬ Same a b y z

theorem Busy.flip (w : Busy a b x) (h : Basic a b) : Busy b a x := by
  obtain ⟨i,m,n⟩ := w
  exact ⟨i,h.perm.mem_iff.mp m,fun r => n (Iff.symm r)⟩

theorem Six.flip (s : Six a b) (h : Basic a b) : Six b a := by
  obtain ⟨x,m,w,y,i,z,j,u,v,n⟩ := s
  exact ⟨x,h.perm.mem_iff.mp m,w.flip h,y,h.perm.mem_iff.mp i,z,h.perm.mem_iff.mp j,
    Iff.symm u,Iff.symm v,fun r => n (Iff.symm r)⟩

theorem eq_index (mx : x ∈ a) (my : y ∈ a) (e : a.idxOf x = a.idxOf y) : x = y := by
  have ex := List.getElem_idxOf (List.idxOf_lt_length_of_mem mx)
  have ey := List.getElem_idxOf (List.idxOf_lt_length_of_mem my)
  rw [←ex,←ey]
  simp [e]

theorem Same.symm (h : Basic a b) (mx : x ∈ a) (my : y ∈ a) (s : Same a b x y) :
    Same a b y x := by
  have eq : a.idxOf x = a.idxOf y ↔ b.idxOf x = b.idxOf y :=
    ⟨fun e => congrArg (fun i => b.idxOf i) (eq_index mx my e),
      fun e => congrArg (fun i => a.idxOf i)
        (eq_index (h.perm.mem_iff.mp mx) (h.perm.mem_iff.mp my) e)⟩
  unfold Same at s ⊢
  omega

theorem between (h : Basic a b) (s : ¬ Six a b)
    (x₁ : x ∈ a) (y₁ : y ∈ a) (z₁ : z ∈ a) (u : Busy a b x) (v : Busy a b y)
    (r : a.idxOf x < a.idxOf z) (t : a.idxOf z ≤ a.idxOf y)
    (e : b.idxOf x < b.idxOf y) : b.idxOf x < b.idxOf z ∧ b.idxOf z ≤ b.idxOf y := by
  have xy : Same a b x y := iff_of_true (by omega) e
  by_cases xz : b.idxOf x < b.idxOf z
  · have yz : Same a b y z := Classical.byContradiction
      (fun n => s ⟨x,x₁,u,y,y₁,z,z₁,xy,iff_of_true r xz,n⟩)
    exact ⟨xz,Nat.le_of_not_gt (fun bad => (Nat.not_lt.mpr t) (yz.mpr bad))⟩
  have yz : Same a b y z := iff_of_false (by omega) (by omega)
  exact False.elim (s ⟨y,y₁,v,x,x₁,z,z₁,Same.symm h x₁ y₁ xy,yz,fun q => xz (q.mp r)⟩)

theorem next (nd : a.Nodup) (lt : a.idxOf x + 1 < a.length) :
    ∃ y ∈ a, a.idxOf y = a.idxOf x + 1 := by
  exact ⟨a[a.idxOf x + 1],List.getElem_mem _,nd.idxOf_getElem _ lt⟩

theorem same_next (h : Basic a b) (s : ¬Six a b) (x₁ : x ∈ a) (y₁ : y ∈ a)
    (u : Busy a b x) (v : Busy a b y) (l : a.idxOf x < a.idxOf y)
    (r : b.idxOf x < b.idxOf y) :
    ∃ z ∈ a, a.idxOf z = a.idxOf x + 1 ∧ b.idxOf z = b.idxOf x + 1 := by
  have xm := h.perm.mem_iff.mp x₁
  have ym := h.perm.mem_iff.mp y₁
  obtain ⟨z,mz,iz⟩ := next (x := x) h.nodup (by have := List.idxOf_lt_length_of_mem y₁; omega)
  obtain ⟨t,mt,it⟩ := next (x := x) h.flip.nodup (by have := List.idxOf_lt_length_of_mem ym; omega)
  have ta := h.perm.mem_iff.mpr mt
  have z' := between h s x₁ y₁ mz u v (by omega) (by omega) r
  have t' := between h.flip (fun p => s (p.flip h.flip)) xm ym mt
    (u.flip h) (v.flip h) (by omega) (by omega) l
  have same : Same a b z t := Classical.byContradiction (fun bad =>
    s ⟨x,x₁,u,z,mz,t,ta,iff_of_true (by omega) z'.1,iff_of_true t'.1 (by omega),bad⟩)
  have eq : z = t := eq_index mz ta (by unfold Same at same; omega)
  exact ⟨z,mz,iz,by rw [eq,it]⟩

theorem adj (nd : a.Nodup) (x₁ : x ∈ a) (y₁ : y ∈ a)
    (e : a.idxOf y = a.idxOf x + 1) : ∃ u v, a = u ++ x::y::v := by
  obtain ⟨l,r,rfl⟩ := List.mem_iff_append.mp x₁
  obtain ⟨_,nd',fresh⟩ := List.nodup_append.mp nd
  have xm : x ∉ l := fun m => fresh _ m _ List.mem_cons_self rfl
  rw [List.idxOf_append,List.idxOf_append,ite_eq_right xm,List.idxOf_cons_self] at e
  have ym : y ∉ l := by
    intro m; rw [ite_eq_left m] at e
    have := List.idxOf_lt_length_of_mem m
    omega
  rw [ite_eq_right ym] at e
  have eq : (x::r).idxOf y = 1 := by omega
  have ne : x ≠ y := fun h => by subst y; simp at eq
  obtain ⟨i,t,rfl⟩ := List.exists_cons_of_ne_nil
    (show r ≠ [] by intro hr; simp [hr,ym,Ne.symm ne] at y₁)
  rw [List.idxOf_cons] at eq
  have same : i = y := by
    by_cases h : i = y
    · exact h
    simp [ne,List.idxOf_cons,h] at eq
  exact ⟨l,t,by rw [same]⟩

theorem adj_after (nd : (p::(a ++ [q])).Nodup) (x₁ : x ∈ a) (y₁ : y ∈ a)
    (e : a.idxOf y = a.idxOf x + 1) : after x (p::(a ++ [q])) = some y := by
  obtain ⟨l,r,rfl⟩ := adj (List.nodup_append.mp (List.nodup_cons.mp nd).2).1 x₁ y₁ e
  have fresh : x ∉ p::l := fun m =>
    (List.nodup_append.mp (show ((p::l) ++ x::y::(r ++ [q])).Nodup by simpa using nd)).2.2
      _ m _ List.mem_cons_self rfl
  simpa [after] using after_skip x (p::l) (x::y::(r ++ [q])) fresh

structure Core (p q : Nat) (a b : Row) : Prop where
  whole : Basic (p::(a ++ [q])) (q::(b ++ [p]))
  clean : Clean (p::(a ++ [q])) (q::(b ++ [p]))
  miss : ¬ Six a b

theorem Core.mid (d : Core p q a b) : Basic a b := by
  have ha := (List.nodup_append.mp (List.nodup_cons.mp d.whole.nodup).2).1
  have hb := (List.nodup_append.mp (List.nodup_cons.mp d.whole.flip.nodup).2).1
  have mp := (List.nodup_cons.mp d.whole.nodup).1
  have mq := (List.nodup_cons.mp d.whole.flip.nodup).1
  have pa := (List.nodup_append.mp (List.nodup_cons.mp d.whole.nodup).2).2.2
  have pb := (List.nodup_append.mp (List.nodup_cons.mp d.whole.flip.nodup).2).2.2
  refine ⟨ha,(List.perm_ext_iff_of_nodup ha hb).mpr ?_⟩
  intro i
  have eq := d.whole.perm.mem_iff (a := i)
  simp at eq mp mq
  by_cases ip : i = p
  · subst i; exact iff_of_false mp.1 (fun m => pb _ m _ List.mem_cons_self rfl)
  by_cases iq : i = q
  · subst i; exact iff_of_false (fun m => pa _ m _ List.mem_cons_self rfl) mq.1
  simpa [ip,iq] using eq

theorem Core.not_both (d : Core p q a b) (x₁ : x ∈ a) (y₁ : y ∈ a)
    (u : Busy a b x) (v : Busy a b y) (l : a.idxOf x < a.idxOf y)
    (r : b.idxOf x < b.idxOf y) : False := by
  obtain ⟨z,mz,iz,jz⟩ := same_next d.mid d.miss x₁ y₁ u v l r
  exact d.clean x (.inl ⟨z,adj_after d.whole.nodup x₁ mz iz,
    adj_after d.whole.flip.nodup (d.mid.perm.mem_iff.mp x₁) (d.mid.perm.mem_iff.mp mz) jz⟩)

end Pattern
end Qwe.Rauzy.Plain
