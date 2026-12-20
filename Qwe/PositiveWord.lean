import Qwe.Quadratic

/-!
# Plain positive permutations and the regular equation bound (§7)

The only result used from outside the development is the indicated
special case of the Day–Manea bound, supplied explicitly as an argument.
Length preservation and the connection to elementary extensions are
checked here. Shortening acts on the first common component even when
the permutations obtained after projection are reducible.
-/

namespace Qwe.Rauzy

inductive EqualSteps : Nat → Eqn → Eqn → Prop where
  | nil (e : Eqn) : EqualSteps 0 e e
  | cons {e f g : Eqn} {k : Nat} (one : Step e f) (same : Qwe.size e = Qwe.size f)
      (rest : EqualSteps k f g) : EqualSteps (k+1) e g

def plainEq (u v : List Nat) : Eqn := (u.map Sym.var,v.map Sym.var)

def NoSplit (u v : List Nat) :=
  ∀ a b c d : List Nat, u = a ++ c → v = b ++ d → a.Perm b → a ≠ [] → c = []

/-- Theorem 8.11 of Day and Manea, restricted to the basic case of
permutations of variables. Only the graph of length-preserving steps
is used. The constant C multiplies the tenth power of equation size. -/
def DayManea (C : Nat) : Prop :=
  ∀ (u v : List Nat), 2 ≤ u.length → u.Nodup → u.Perm v → NoSplit u v →
    ∀ (f : Eqn) (k : Nat), EqualSteps k (plainEq u v) f →
      ∃ j ≤ C * Qwe.size (plainEq u v) ^ 10, EqualSteps j (plainEq u v) f

namespace Plain

inductive Shift (x : Nat) : List Nat → List Nat → Prop where
  | take {y : Nat} {a c : List Nat} (diff : x ≠ y) :
      Shift x (y :: (a ++ x :: c)) (a ++ y :: x :: c)

inductive Slides : Nat → List Nat → List Nat → List Nat → List Nat → Prop where
  | nil (u v : List Nat) : Slides 0 u v u v
  | top {x : Nat} {u v v' w z : List Nat} {k : Nat} (one : Shift x v v')
      (rest : Slides k (x::u) v' w z) : Slides (k+1) (x::u) v w z
  | bottom {x : Nat} {u v u' w z : List Nat} {k : Nat} (one : Shift x u u')
      (rest : Slides k u' (x::v) w z) : Slides (k+1) u (x::v) w z

variable {x y k : Nat} {u v w z a c d s t : List Nat}

theorem Shift.perm (h : Shift x u v) : u.Perm v := by
  cases h
  exact List.perm_middle.symm


private theorem fixed (h : x ∉ u) :
    ext x (.var y) (u.map Sym.var) = u.map Sym.var := by
  induction u with
  | nil => rfl
  | cons i u ih =>
    have ne : i ≠ x := fun eq => h (eq ▸ List.mem_cons_self ..)
    have m := ih (fun e => h (List.mem_cons_of_mem _ e))
    simp [ext,subst] at m ⊢
    rw [m]
    simp [ne]

private theorem Shift.extend (h : Shift x u v) (nd : u.Nodup) :
    ∃ y r, u = y::r ∧ x ≠ y ∧ ext x (.var y) (r.map Sym.var) = v.map Sym.var := by
  cases h with
  | @take y a c n =>
    have fresh := (List.nodup_cons.mp nd).2
    rw [List.nodup_append] at fresh
    have ha : x ∉ a := fun m => fresh.2.2 _ m _ (List.mem_cons_self ..) rfl
    have hc := (List.nodup_cons.mp fresh.2.1).1
    refine ⟨y,_,rfl,n,?_⟩
    rw [List.map_append,List.map_append]
    have eq (p q : Word) : ext x (.var y) (p ++ q) =
        ext x (.var y) p ++ ext x (.var y) q := by simp [ext,subst]
    rw [eq,fixed ha]
    have f := fixed (y := y) hc
    simp [ext,subst] at f ⊢
    rw [f]

theorem Shift.step (h : Shift x v w) (nd : v.Nodup) (fresh : x ∉ u) :
    Step (plainEq (x::u) v) (plainEq (x::u) w) := by
  obtain ⟨y,t,rfl,ne,eq⟩ := h.extend nd
  have st := Step.extendL (x := x) (u := u.map Sym.var) (v := t.map Sym.var)
    (y := .var y) (by simp [Ne.symm ne])
  rw [eq,fixed fresh] at st
  exact st

theorem Slides.forward (r : Slides k u v w z) (nd : u.Nodup) (perm : u.Perm v) :
    EqualSteps k (plainEq u v) (plainEq w z) := by
  induction r with
  | nil => exact .nil _
  | top one _ ih =>
    have st := one.step (perm.nodup nd) (List.nodup_cons.mp nd).1
    exact .cons st (by simp [Qwe.size,plainEq,one.perm.length_eq]) (ih nd (perm.trans one.perm))
  | bottom one _ ih =>
    have st := one.step nd (List.nodup_cons.mp (perm.nodup nd)).1
    exact .cons st.flip (by simp [Qwe.size,plainEq,one.perm.length_eq])
      (ih (one.perm.nodup nd) (one.perm.symm.trans perm))


private theorem Shift.exists (m : x ∈ v) (h : x ≠ y) : ∃ w, Shift x (y::v) w := by
  obtain ⟨a,c,rfl⟩ := List.mem_iff_append.mp m
  exact ⟨_,.take h⟩

private theorem shifted (nd : (x::u).Nodup) (perm : (x::u).Perm (y::v)) (ne : y ≠ x) :
    ∃ w, Shift x (y::v) w ∧
      (Sym.var x :: ext x (.var y) (u.map Sym.var), ext x (.var y) (v.map Sym.var)) =
        plainEq (x::u) w := by
  have m := perm.mem_iff.mp (List.mem_cons_self ..)
  obtain ⟨w,s⟩ := Shift.exists ((List.mem_cons.mp m).resolve_left ne.symm) ne.symm
  obtain ⟨i,t,e,_,h⟩ := s.extend (perm.nodup nd)
  cases e
  rw [fixed (List.nodup_cons.mp nd).1,h]
  exact ⟨w,s,rfl⟩

private theorem invert {f : Eqn} (nd : (x::u).Nodup) (perm : (x::u).Perm (y::v))
    (st : Step (plainEq (x::u) (y::v)) f) (len : Qwe.size (plainEq (x::u) (y::v)) = Qwe.size f) :
    (∃ w, Shift x (y::v) w ∧ f = plainEq (x::u) w) ∨
    (∃ w, Shift y (x::u) w ∧ f = plainEq w (y::v)) := by
  simp only [plainEq,List.map_cons] at st len
  cases st with
  | eraseL =>
    have a := erase_len x (u.map Sym.var)
    have c := erase_len x (Sym.var y :: v.map Sym.var)
    simp only [Qwe.size,List.length_cons] at len a c
    omega
  | eraseR =>
    have a := erase_len y (Sym.var x :: u.map Sym.var)
    have c := erase_len y (v.map Sym.var)
    simp only [Qwe.size,List.length_cons] at len a c
    omega
  | cancel => simp [Qwe.size] at len; omega
  | extendL h => exact .inl (shifted nd perm (by simpa using h))
  | extendR h =>
    obtain ⟨w,s,e⟩ := shifted (perm.nodup nd) perm.symm (by simpa using h)
    exact .inr ⟨w,s,congrArg Prod.swap e⟩

private theorem symbols_inj (h : u.map Sym.var = v.map Sym.var) : u = v := by
  let f : Sym → Nat := fun a => match a with | .var i => i | .con _ => 0
  have hf (x) : f (Sym.var x) = x := rfl
  simpa [List.map_map,Function.comp_def,hf] using congrArg (List.map f) h


theorem backward (r : EqualSteps k (plainEq u v) (plainEq w z))
    (nd : u.Nodup) (perm : u.Perm v) : Slides k u v w z := by
  induction k generalizing u v with
  | zero =>
    have h : ∀ a b, EqualSteps 0 a b → a = b := by intro a b p; cases p; rfl
    have e := h _ _ r
    obtain ⟨rfl,rfl⟩ : u = w ∧ v = z :=
      ⟨symbols_inj (Prod.mk.inj e).1,symbols_inj (Prod.mk.inj e).2⟩
    exact .nil _ _
  | succ k ih =>
    cases r with
    | cons st len rest =>
      cases u with
      | nil =>
        have := perm.nil_eq
        subst v
        cases st
      | cons x u =>
        cases v with
        | nil => cases perm.eq_nil
        | cons y v =>
          rcases invert nd perm st len with ⟨a,s,rfl⟩ | ⟨a,s,rfl⟩
          · exact .top s (ih rest nd (perm.trans s.perm))
          · exact .bottom s (ih rest (s.perm.nodup nd) (s.perm.symm.trans perm))

theorem Shift.append (r : Shift x u v) (t : List Nat) : Shift x (u ++ t) (v ++ t) := by
  cases r with
  | take n =>
    simp only [List.cons_append,List.append_assoc]
    exact .take n

theorem Slides.append (r : Slides k u v w z) (s t : List Nat) :
    Slides k (u ++ s) (v ++ t) (w ++ s) (z ++ t) := by
  induction r with
  | nil => exact .nil _ _
  | top s _ ih => exact .top (s.append _) ih
  | bottom s _ ih => exact .bottom (s.append _) ih

private theorem Shift.single (h : Shift x u v) (j : Shift x u w) (nd : u.Nodup) : v = w := by
  obtain ⟨i,t,rfl,_,a⟩ := h.extend nd
  obtain ⟨o,r,e,_,b⟩ := j.extend nd
  cases e
  exact symbols_inj (a.symm.trans b)


private theorem Shift.restrict (r : Shift x ((y::u) ++ s) v)
    (nd : ((y::u) ++ s).Nodup) (m : x ∈ y::u) :
    ∃ c, Shift x (y::u) c ∧ v = c ++ s := by
  obtain ⟨o,w,e,ne,_⟩ := r.extend nd
  have diff : x ≠ y := by cases e; exact ne
  obtain ⟨c,p⟩ := Shift.exists ((List.mem_cons.mp m).resolve_left diff) diff
  exact ⟨c,p, r.single (p.append s) nd⟩

private theorem Slides.restrict (r : Slides k (u ++ s) (v ++ t) w z)
    (nd : (u ++ s).Nodup) (pr : (u ++ s).Perm (v ++ t)) (pos : u ≠ []) (perm : u.Perm v) :
    ∃ i j, Slides k u v i j ∧ w = i ++ s ∧ z = j ++ t := by
  induction k generalizing u v with
  | zero =>
    cases r
    exact ⟨_,_,.nil _ _,rfl,rfl⟩
  | succ k ih =>
    obtain ⟨x,u,rfl⟩ := List.exists_cons_of_ne_nil pos
    obtain ⟨y,v,rfl⟩ := List.exists_cons_of_ne_nil
      (show v ≠ [] by intro eq; subst v; cases perm.eq_nil)
    cases r with
    | top one rest =>
      obtain ⟨c,h,rfl⟩ := Shift.restrict (s := t) (u := v) (y := y)
        one (pr.nodup nd) (perm.mem_iff.mp (List.mem_cons_self ..))
      obtain ⟨i,j,r,e,f⟩ := ih (u := x::u) (v := c) rest nd
        (pr.trans one.perm) pos (perm.trans h.perm)
      exact ⟨i,j,.top h r,e,f⟩
    | bottom one rest =>
      obtain ⟨c,h,rfl⟩ := Shift.restrict (s := s) (u := u) (y := x)
        one nd (perm.mem_iff.mpr (List.mem_cons_self ..))
      have pc := h.perm.symm.trans perm
      have ne : c ≠ [] := by intro e; subst c; cases pc.nil_eq
      obtain ⟨i,j,r,e,f⟩ := ih (u := c) (v := y::v) rest
        (one.perm.nodup nd) (one.perm.symm.trans pr) ne pc
      exact ⟨i,j,.bottom h r,e,f⟩


private theorem nontrivial {k : Nat} (r : Slides (k+1) u v w z) (p : u.Perm v) :
    2 ≤ u.length := by
  cases r with
  | top a _ =>
    cases a
    rw [p.length_eq]
    simp
    omega
  | bottom a _ =>
    cases a
    simp
    omega

namespace Slides

/-- Restrict to a shortest common prefix, shorten there, and reattach
the untouched suffixes. This also covers reducible projections. -/
theorem shorten {C : Nat} (dm : DayManea C) (r : Slides k u v w z)
    (nd : u.Nodup) (perm : u.Perm v) :
    ∃ j ≤ C * (2 * u.length) ^ 10, Slides j u v w z := by
  generalize hn : u.length = n
  induction n using Nat.strongRecOn generalizing u v w z with
  | ind n ih =>
    by_cases basic : NoSplit u v
    · cases k with
      | zero => exact ⟨0,Nat.zero_le _,r⟩
      | succ k =>
        obtain ⟨j,h,p⟩ := dm u v (nontrivial r perm) nd perm basic _ _ (r.forward nd perm)
        have eq : Qwe.size (plainEq u v) = 2 * u.length := by
          simp [Qwe.size,plainEq,perm.length_eq,Nat.two_mul]
        rw [← hn]; exact ⟨j,eq ▸ h,backward p nd perm⟩
    · simp only [NoSplit,Classical.not_forall] at basic
      obtain ⟨a,b,c,d,rfl,rfl,pr,nz,nc⟩ := basic
      obtain ⟨i,q,path,rfl,rfl⟩ := r.restrict nd perm nz pr
      have ht : a.length < (a ++ c).length := by
        rw [List.length_append]
        have := List.length_pos_iff.mpr nc
        omega
      obtain ⟨j,cost,short⟩ := ih a.length (by omega) path (List.nodup_append.mp nd).1 pr rfl
      rw [← hn]
      exact ⟨j,Nat.le_trans cost (Nat.mul_le_mul_left _
        (Nat.pow_le_pow_left (Nat.mul_le_mul_left _ (Nat.le_of_lt ht)) _)), short.append c d⟩

end Slides
end Plain
end Qwe.Rauzy
