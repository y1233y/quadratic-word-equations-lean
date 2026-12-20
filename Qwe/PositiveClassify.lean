import Qwe.PositivePattern

/-! Classification of clean standard pairs without the six-name pattern. -/
namespace Qwe.Rauzy.Plain.Pattern
variable {x y z t p q : Nat} {a b c d : Row}

theorem idle (h : ¬Busy a b x) (m : y ∈ a) : Same a b x y :=
  Classical.byContradiction fun n => h ⟨_,m,n⟩

theorem last_after (nd : (p::(a ++ [q])).Nodup) (m : x ∈ a)
    (last : a.idxOf x + 1 = a.length) : after x (p::(a ++ [q])) = some q := by
  obtain ⟨l,r,rfl⟩ := List.mem_iff_append.mp m
  have nd' := (List.nodup_append.mp (List.nodup_cons.mp nd).2).1
  have fresh : x ∉ l := fun m => (List.nodup_append.mp nd').2.2 _ m _ List.mem_cons_self rfl
  rw [List.idxOf_append,ite_eq_right fresh,List.idxOf_cons_self] at last
  have nil : r = [] := by simp at last; exact last
  subst r
  have out : p ≠ x := fun h => (List.nodup_cons.mp nd).1 (by simp [h])
  simp only [List.append_assoc,List.cons_append,List.nil_append]
  rw [after,ite_eq_right out,after_skip _ _ _ fresh]
  simp [after]

theorem Core.last (d : Core p q a b) (m : x ∈ a) (last : a.idxOf x + 1 = a.length) :
    Busy a b x := by
  apply Classical.byContradiction
  intro h
  have n := d.mid.perm.mem_iff.mp m
  have endpoint : b.idxOf x + 1 = b.length := by
    have lt := List.idxOf_lt_length_of_mem n
    by_cases e : b.idxOf x + 1 < b.length
    · obtain ⟨y,my,iy⟩ := next d.mid.flip.nodup e
      have mt := d.mid.perm.mem_iff.mpr my
      have hi := (idle h mt).mpr (by omega)
      have := List.idxOf_lt_length_of_mem mt
      omega
    omega
  exact d.clean x (.inr ⟨last_after d.whole.nodup m last,last_after d.whole.flip.nodup n endpoint⟩)

theorem Core.busy (d : Core p q a b) (m : y ∈ a) (later : 0 < a.idxOf y) :
    Busy a b y := by
  have ym := List.idxOf_lt_length_of_mem m
  apply Classical.byContradiction
  intro h
  obtain ⟨z,mz,iz⟩ : ∃ z ∈ a, a.idxOf z + 1 = a.length :=
    ⟨a[a.length - 1]'(by omega),List.getElem_mem _,by rw [d.mid.nodup.idxOf_getElem]; omega⟩
  have act := d.last mz iz
  have yz : a.idxOf y < a.idxOf z := by
    have ne : a.idxOf y ≠ a.idxOf z := fun e => h ((eq_index m mz e).symm ▸ act)
    omega
  obtain ⟨x,mx,ix⟩ : ∃ x ∈ a, a.idxOf x + 1 = a.idxOf y :=
    ⟨a[a.idxOf y - 1]'(by omega),List.getElem_mem _,by rw [d.mid.nodup.idxOf_getElem]; omega⟩
  have xy := (Same.symm d.mid m mx (idle h mx)).mp (by omega)
  have yz' := (idle h mz).mp yz
  have off : ¬Busy a b x := fun busy =>
    d.not_both mx mz busy act (by omega) (by omega)
  have nxt : b.idxOf y = b.idxOf x + 1 := by
    have bylen := List.idxOf_lt_length_of_mem (d.mid.perm.mem_iff.mp m)
    obtain ⟨t,mt,it⟩ := next (x := x) d.mid.flip.nodup (by omega)
    have mt' := d.mid.perm.mem_iff.mpr mt
    have xt := (idle off mt').mpr (by omega)
    have ty := Same.symm d.mid m mt' (idle h mt')
    unfold Same at ty
    omega
  exact d.clean x (.inl ⟨y,adj_after d.whole.nodup mx m ix.symm,adj_after d.whole.flip.nodup
    (d.mid.perm.mem_iff.mp mx) (d.mid.perm.mem_iff.mp m) nxt⟩)

private theorem desc (h : Basic a b)
    (lt : ∀ x ∈ a, ∀ y ∈ a, a.idxOf x < a.idxOf y → b.idxOf y < b.idxOf x) :
    a.reverse = b := by
  refine ((List.reverse_perm a).trans h.perm).eq_of_pairwise
    (le := fun x y => b.idxOf x < b.idxOf y) (fun i j _ _ u v => by omega) ?_ ?_
  · rw [List.pairwise_reverse,List.pairwise_iff_getElem]
    intro i j hi hj ij
    apply lt _ (List.getElem_mem _) _ (List.getElem_mem _)
    rwa [h.nodup.idxOf_getElem,h.nodup.idxOf_getElem]
  · rw [List.pairwise_iff_getElem]
    intro i j hi hj ij
    rwa [h.flip.nodup.idxOf_getElem,h.flip.nodup.idxOf_getElem]

theorem Core.down (d : Core p q a b) (mx : x ∈ a) (my : y ∈ a)
    (bx : Busy a b x) (by' : Busy a b y) (xy : a.idxOf x < a.idxOf y) :
    b.idxOf y < b.idxOf x := by
  have n : ¬b.idxOf x < b.idxOf y := d.not_both mx my bx by' xy
  have e : b.idxOf x ≠ b.idxOf y := fun r => (Nat.ne_of_lt xy) (congrArg (fun i => a.idxOf i)
    (eq_index (d.mid.perm.mem_iff.mp mx) (d.mid.perm.mem_iff.mp my) r))
  omega

theorem Core.shape (d : Core p q a b) : Exceptional (p::(a ++ [q])) (q::(b ++ [p])) := by
  by_cases act : ∀ x ∈ a, Busy a b x
  · have r := desc d.mid (fun x m y n => d.down m n (act x m) (act y n))
    subst b
    exact .inl ⟨p,q,a,rfl,rfl⟩
  simp only [Classical.not_forall] at act
  obtain ⟨x,mx,hx⟩ := act
  have e : a.idxOf x = 0 := Nat.eq_zero_of_not_pos (fun pos => hx (d.busy mx pos))
  have f : b.idxOf x = 0 := by
    have len := List.idxOf_lt_length_of_mem (d.mid.perm.mem_iff.mp mx)
    apply Nat.eq_zero_of_not_pos
    intro pos
    have m : b[0] ∈ a := d.mid.perm.mem_iff.mpr (List.getElem_mem _)
    have s := Same.symm d.mid mx m (idle hx m)
    have idx := d.mid.flip.nodup.idxOf_getElem 0 (by omega)
    unfold Same at s; omega
  obtain ⟨u,rfl⟩ : ∃ u, a = x::u := by
    cases a with
    | nil => contradiction
    | cons i u =>
      by_cases ix : i = x
      · exact ⟨u,by rw [ix]⟩
      · simp [List.idxOf_cons,ix] at e
  obtain ⟨v,rfl⟩ : ∃ v, b = x::v := by
    have hit := d.mid.perm.mem_iff.mp mx
    cases b with
    | nil => contradiction
    | cons i v =>
      by_cases ix : i = x
      · exact ⟨v,by rw [ix]⟩
      · simp [List.idxOf_cons,ix] at f
  have huv : Basic u v := ⟨(List.nodup_cons.mp d.mid.nodup).2,d.mid.perm.cons_inv⟩
  have eq : u.reverse = v := by
    apply desc huv
    intro i mi j mj r
    have xi : x ≠ i := fun e => (List.nodup_cons.mp d.mid.nodup).1 (e.symm ▸ mi)
    have xj : x ≠ j := fun e => (List.nodup_cons.mp d.mid.nodup).1 (e.symm ▸ mj)
    have m := List.mem_cons_of_mem x mi
    have n := List.mem_cons_of_mem x mj
    have bi := d.busy m (by simp [List.idxOf_cons,xi])
    have bj := d.busy n (by simp [List.idxOf_cons,xj])
    have out := d.down m n bi bj (by simpa [List.idxOf_cons,xi,xj])
    simpa [List.idxOf_cons,xi,xj] using out
  subst v
  exact .inr ⟨p,q,x,u,rfl,rfl⟩

end Qwe.Rauzy.Plain.Pattern
