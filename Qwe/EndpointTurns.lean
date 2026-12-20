import Qwe.Endpoint

/-! A length-preserving elementary extension moves the losing tag
without changing its symbol or creating a new tag. Conversely, each
tagged move is a single step of the original equation. -/
namespace Qwe.Endpoint

variable {s t r : Pair} {i k : Nat} {y : Letter} {u v : Row}

private theorem ins_zero (e : occ i (u.map Prod.fst) = 0) : ins i y u = u := by
  induction u with
  | nil => rfl
  | cons x u ih =>
    simp only [List.map_cons,occ] at e
    have ne : x.1 ≠ .var i := by intro h; simp [h] at e
    have same := ih (by simpa [ne] using e)
    simp [ins,ne] at same ⊢
    exact same

private theorem ins_one (e : occ i (u.map Prod.fst) = 1) : (y::u).Perm (ins i y u) := by
  induction u with
  | nil => contradiction
  | cons x u ih =>
    simp only [List.map_cons,occ] at e
    change (y::x::u).Perm ((if x.1 = .var i then [y,x] else [x]) ++ ins i y u)
    by_cases h : x.1 = .var i
    · rw [ite_eq_left h,ins_zero (by simp [h] at e; exact e)]
      exact .rfl
    · rw [ite_eq_right h]
      exact (List.Perm.swap x y u).trans (.cons x (ih (by simpa [h] using e)))

private theorem perm_left (ne : y.1 ≠ .var i) (two : twice ((.var i,k)::u,y::v) i) :
    (flat ((.var i,k)::u,y::v)).Perm (flat ((.var i,k)::ins i y u,ins i y v)) := by
  simp [twice,flat,occ,ne] at two
  have hit : occ i ((u ++ v).map Prod.fst) = 1 := by simp; omega
  have p := ins_one (y := y) hit
  rw [show ins i y (u ++ v) = ins i y u ++ ins i y v by simp [ins]] at p
  exact .cons _ (List.perm_middle.trans p)

theorem Turn.perm (h : Turn s t) : (flat s).Perm (flat t) := by
  cases h with
  | left ne two => exact perm_left ne two
  | @right i k y u v ne two =>
    have two' : twice ((.var i,k)::v,y::u) i := by
      simp [twice,flat,occ,ne] at two ⊢; omega
    exact List.perm_append_comm.trans ((perm_left ne two').trans List.perm_append_comm)

theorem Route.perm (h : Route s t) : (flat s).Perm (flat t) := by
  induction h with
  | nil => exact .rfl
  | cons a _ ih => exact a.perm.trans ih

theorem erase_ins (i : Nat) (y : Letter) (u : Row) :
    (ins i y u).map Prod.fst = ext i y.1 (u.map Prod.fst) := by
  induction u with
  | nil => rfl
  | cons a u ih =>
    by_cases e : a.1 = .var i
    · simp [ins,ext,subst,e] at ih ⊢; exact ih
    · simp [ins,ext,subst,e] at ih ⊢; exact ih

theorem Turn.step (h : Turn s t) : Step (erase s) (erase t) := by
  cases h with
  | left ne _ =>
    simp only [erase,List.map_cons,erase_ins]
    exact .extendL ne
  | right ne _ =>
    simp only [erase,List.map_cons,erase_ins]
    exact .extendR ne

theorem Turn.same (h : Turn s t) : size (erase s) = size (erase t) := by
  simpa [size,erase,flat] using h.perm.length_eq

theorem Turn.single_left (ne : y.1 ≠ .var i) (two : twice ((.var i,k)::u,y::v) i) :
    Bound.Single ⟨false,.var i,y.1⟩ (erase ((.var i,k)::u,y::v))
      (erase ((.var i,k)::ins i y u,ins i y v)) := by
  have h := (Turn.left ne two).same.symm
  simp only [erase,List.map_cons,erase_ins] at h ⊢
  exact ⟨⟨_,rfl⟩,⟨_,rfl⟩,⟨_,rfl⟩,i,rfl,.cons ne h (.nil _)⟩

theorem Turn.single_right (ne : y.1 ≠ .var i) (two : twice (y::u,(.var i,k)::v) i) :
    Bound.Single ⟨true,.var i,y.1⟩ (erase (y::u,(.var i,k)::v))
      (erase (ins i y u,(.var i,k)::ins i y v)) := by
  have h := (Turn.right ne two).same.symm
  simp only [erase,List.map_cons,erase_ins] at h ⊢
  have e : size (.var i :: ext i y.1 (v.map Prod.fst),ext i y.1 (u.map Prod.fst)) =
      size (.var i :: v.map Prod.fst,y.1 :: u.map Prod.fst) := by
    simp only [size] at h ⊢; omega
  exact ⟨⟨_,rfl⟩,⟨_,rfl⟩,⟨_,rfl⟩,i,rfl,.cons ne e (.nil _)⟩

theorem Route.snoc (h : Route s t) (m : Turn t r) : Route s r := by
  induction h with
  | nil => exact .cons m (.nil _)
  | cons a _ ih => exact .cons a (ih m)

private theorem tagged (e : Eqn) : ∃ s : Pair, erase s = e ∧ (keys s).Nodup := by
  refine ⟨(e.1.zipIdx,e.2.zipIdx e.1.length),?_,?_⟩
  · simp [erase,List.zipIdx_map_fst]
  · simp only [keys,flat,List.map_append,List.zipIdx_map_snd]
    have eq := List.range'_append_1 (s := 0) (m := e.1.length) (n := e.2.length)
    rw [Nat.zero_add] at eq; rw [eq]
    exact List.nodup_range' _

private theorem tagged_step {e f : Eqn} (eq : erase s = e) (d : Step e f)
    (len : size e = size f) : ∃ t, erase t = f ∧ Turn s t := by
  obtain ⟨a,b⟩ := s
  cases d with
  | @eraseL x u v =>
    have := erase_len x u
    have := erase_len x v
    simp only [size,List.length_cons] at len; omega
  | @eraseR x u v =>
    have := erase_len x u
    have := erase_len x v
    simp only [size,List.length_cons] at len; omega
  | cancel => simp [size] at len; omega
  | @extendL x y u v ne =>
    obtain ⟨p,q⟩ := Prod.mk.inj eq
    obtain ⟨⟨z,k⟩,l,rfl,rfl,rfl⟩ := List.map_eq_cons_iff.mp p
    obtain ⟨o,r,rfl,rfl,rfl⟩ := List.map_eq_cons_iff.mp q
    have two : twice ((.var x,k)::l,o::r) x := by
      simp only [size,List.length_cons,ext_len] at len
      simp [twice,flat,occ,ne]; omega
    exact ⟨_,by simp [erase,erase_ins],Turn.left ne two⟩
  | @extendR x y u v ne =>
    obtain ⟨p,q⟩ := Prod.mk.inj eq
    obtain ⟨o,l,rfl,rfl,rfl⟩ := List.map_eq_cons_iff.mp p
    obtain ⟨⟨z,k⟩,r,rfl,rfl,rfl⟩ := List.map_eq_cons_iff.mp q
    have two : twice (o::l,(.var x,k)::r) x := by
      simp only [size,List.length_cons,ext_len] at len
      simp [twice,flat,occ,ne]; omega
    exact ⟨_,by simp [erase,erase_ins],Turn.right ne two⟩

/-- Tags are assigned once at the start. A route transports the
same labels to the prescribed final equation, even if two labels
belong to the same variable. -/
theorem carry {e f : Eqn} (path : SameSize e f) :
    ∃ s t : Pair, erase s = e ∧ erase t = f ∧ (keys s).Nodup ∧ Route s t := by
  induction path with
  | refl =>
    obtain ⟨s,eq,nd⟩ := tagged e
    exact ⟨s,s,eq,eq,nd,.nil s⟩
  | snoc _ d len ih =>
    obtain ⟨s,t,a,b,nd,p⟩ := ih
    obtain ⟨r,c,m⟩ := tagged_step b d len
    exact ⟨s,r,a,c,nd,p.snoc m⟩

end Qwe.Endpoint
