import Qwe.RauzyCore
import Qwe.AssemblyClaims

/-!
# The parity invariant of §6.1

Number the two matchings independently. Labels are read without regard
to direction, hence reversing a gap preserves its number. Numbers only
need to be distinct within each row. The formula I below uses exactly
the order of the bottom names in the top numbering and the number of
negative variables. We also give its equivalent row-by-row formula.
-/
namespace Qwe.Rauzy
namespace Parity

/-- Number of pairs out of increasing order. -/
def inv : List Nat → Nat
  | [] => 0
  | x::xs => inv xs + xs.countP (fun y => decide (y < x))

def relative (top bottom : List Nat) := bottom.map (fun i => top.idxOf i)

private theorem inv_cons (x : Nat) (u : List Nat) : inv (x::u) =
    inv u + u.countP (fun y => decide (y < x)) := rfl

private theorem swap_pair (x y : Nat) (v : List Nat) (ne : x ≠ y) :
    (inv (x::y::v) + 1) % 2 = inv (y::x::v) % 2 := by
  by_cases lt : x < y
  · have gt : ¬ y < x := by omega
    simp [inv,lt,gt]
    omega
  · have gt : y < x := by omega
    simp [inv,lt,gt]
    omega

/-- Moving the first entry past a prefix changes the inversion parity
    by the length of the prefix. -/
theorem move_head (x : Nat) (u v : List Nat) (free : x ∉ u) :
    (inv (x :: (u ++ v)) + u.length) % 2 = inv (u ++ x::v) % 2 := by
  induction u with
  | nil => simp
  | cons y u ih =>
    rw [List.mem_cons,not_or] at free
    have shift := ih free.2
    have step := swap_pair x y (u ++ v) free.1
    have eq := (List.perm_middle (a := x) (l₁ := u) (l₂ := v)).countP_eq
      (fun i => decide (i < y))
    rw [inv_cons y (x :: _)] at step
    rw [List.cons_append,List.cons_append,List.length_cons,inv_cons y _,eq]
    omega

theorem relabel {u v : List Nat} (p : u.Perm v) (nd : u.Nodup)
    (f : Nat → Nat) (inj : ∀ x ∈ u, ∀ y ∈ u, f x = f y → x = y) :
    (inv (u.map f) + inv (v.map f)) % 2 = (inv u + inv v) % 2 := by
  induction p with
  | nil => rfl
  | @cons x u v p ih =>
    have tail := ih (List.nodup_cons.mp nd).2
      (fun i hi j hj => inj i (List.mem_cons_of_mem _ hi) j (List.mem_cons_of_mem _ hj))
    have a := p.countP_eq (fun i => decide (i < x))
    have b := (p.map f).countP_eq (fun i => decide (i < f x))
    rw [List.map_cons,List.map_cons,inv_cons (f x) _,inv_cons (f x) (v.map f),
        inv_cons x u, inv_cons x v,a,b]
    omega
  | swap x y t =>
    have ne : y ≠ x := fun e => (List.nodup_cons.mp nd).1 (List.mem_cons.mpr (.inl e))
    have nf : f y ≠ f x := fun e => ne (inj y (by simp) x (by simp) e)
    have old := swap_pair y x t ne
    have new := swap_pair _ _ (t.map f) nf
    simp only [List.map_cons]
    omega
  | trans p _ ih jh =>
    have a := ih nd inj
    have b := jh (p.nodup nd) (fun i hi j hj => inj i (p.mem_iff.mpr hi) j (p.mem_iff.mpr hj))
    omega

private theorem succ (u : List Nat) : inv (u.map Nat.succ) = inv u := by
  induction u with
  | nil => rfl
  | cons i u ih => simp [inv,ih,List.countP_map,Function.comp_def]

private theorem identity {u : List Nat} (nd : u.Nodup) : inv (relative u u) = 0 := by
  induction u with
  | nil => rfl
  | cons x u ih =>
    obtain ⟨free,tail⟩ := List.nodup_cons.mp nd
    have eq : relative (x::u) (x::u) = 0 :: (relative u u).map Nat.succ := by
      simp only [relative,List.map_cons,List.idxOf_cons_self,List.map_map]
      apply congrArg (List.cons 0)
      apply List.map_congr_left
      intro i mi
      have ne : x ≠ i := fun e => free (e.symm ▸ mi)
      simp [List.idxOf_cons,ne]
    rw [eq,inv,succ,ih tail]
    simp

theorem relative_parity {u v : List Nat} (p : u.Perm v) (nd : u.Nodup) :
    inv (relative u v) % 2 = (inv u + inv v) % 2 := by
  have inj : ∀ x ∈ u, ∀ y ∈ u, u.idxOf x = u.idxOf y → x = y := by
    intro x hx y hy eq
    have atIndex (z : Nat) (hz : z ∈ u) : u[u.idxOf z]? = some z := by
      have le := List.idxOf_lt_length_iff.mpr hz
      rw [List.getElem?_eq_getElem le,List.getElem_idxOf le]
    have h := atIndex x hx
    rw [eq,atIndex y hy] at h
    exact Option.some.inj h.symm
  have k := relabel p nd (fun i => u.idxOf i) inj
  change (inv (relative u u) + inv (relative u v)) % 2 = _ at k
  rwa [identity nd,Nat.zero_add] at k

/-- Either convention for the relative permutation gives the same parity. -/
theorem relative_swap {u v : List Nat} (p : u.Perm v) (nd : u.Nodup) :
    inv (relative u v) % 2 = inv (relative v u) % 2 := by
  rw [relative_parity p nd,relative_parity p.symm (p.nodup nd),Nat.add_comm]

abbrev Tag := Signed.Row → Nat

def Stable (tag : Tag) := ∀ g, tag (Signed.bar g) = tag g

def tags (tag : Tag) (u : Row) := u.map (fun c => tag c.gap)

def Unique (l r : Tag) (s : State) := (tags l s.1).Nodup ∧ (tags r s.2).Nodup

def signs (u : Row) := u.countP Cell.sign

def weight (tag : Tag) (u : Row) :=
  inv (names u) + inv (tags tag u) + signs u

def direct (l r : Tag) (s : State) := (weight l s.1 + weight r s.2) % 2

/-- Equation (5). The variable permutation is the bottom order after
    numbering names by their positions in the top row. -/
def I (l r : Tag) (s : State) :=
  (inv (relative (names s.1) (names s.2)) +
    inv (tags l s.1) + inv (tags r s.2) + Negative.d (forget s)) % 2

private theorem disagreement {α : Type} (u : List α) (p q : α → Bool) :
    (u.countP p + u.countP q) % 2 = (u.countP (fun i => p i != q i)) % 2 := by
  induction u with
  | nil => rfl
  | cons i u ih =>
    cases a : p i <;> cases b : q i <;> simp [a,b] <;> omega

private theorem signs_eq (u : Row) (nd : (names u).Nodup) :
    signs u = (names u).countP (signAt u) := by
  rw [signs,names,List.countP_map]
  exact List.countP_congr (fun i h => by simp [signAt_mem nd h])

theorem signs_neg (s : State) (v : Valid s) :
    (signs s.1 + signs s.2) % 2 = Negative.d (forget s) % 2 := by
  rw [signs_eq _ v.1,signs_eq _ (v.2.nodup v.1),← v.2.countP_eq (signAt s.2)]
  exact disagreement (names s.1) (signAt s.1) (signAt s.2)

/-- The manuscript formula agrees with the sum of two row parities,
    counting every barred occurrence separately. -/
theorem I_eq (l r : Tag) {s : State} (v : Valid s) :
    I l r s = direct l r s := by
  have sign := signs_neg s v
  have name := relative_parity v.2 v.1
  unfold I direct weight
  omega

structure Transport (l r : Tag) (s t : State) : Prop where
  top : (tags l s.1).Perm (tags l t.1)
  bottom : (tags r s.2).Perm (tags r t.2)

variable {l r : Tag} {s t u : State}

theorem Transport.refl (l r : Tag) (s : State) : Transport l r s s := ⟨.rfl,.rfl⟩

theorem Transport.trans (a : Transport l r s t) (b : Transport l r t u) :
    Transport l r s u := ⟨a.top.trans b.top,a.bottom.trans b.bottom⟩

theorem Transport.symm (a : Transport l r s t) : Transport l r t s :=
  ⟨a.top.symm,a.bottom.symm⟩

theorem Transport.unique (a : Transport l r s t) (h : Unique l r s) :
    Unique l r t := ⟨a.top.nodup h.1,a.bottom.nodup h.2⟩

end Parity

open Parity
variable {l r tag : Tag} {s t u : State} {b : Bool} {a : Act} {as : List Act} {k : Nat}

theorem Win.tags_perm {u v w : Row} (m : Win u v w) (stable : Stable tag) :
    (tags tag v).Perm (tags tag w) := by
  cases m with
  | pos =>
    simp only [tags,List.map_cons,List.map_append]
    exact List.perm_middle.symm
  | neg =>
    simp only [tags,List.map_cons,List.map_append,stable _]
    exact List.perm_middle.symm

/-- In a negative win the losing name passes one more entry than its
    gap tag does. Toggling the sign of the loser supplies the extra unit. -/
theorem Win.parity {u v w : Row} (m : Win u v w) (stable : Stable tag)
    (nd : (names v).Nodup) (labels : (tags tag v).Nodup) :
    weight tag v % 2 = weight tag w % 2 := by
  cases m with
  | @pos x y g r u v diff =>
    have f : y.name ∉ names u := by
      intro h
      exact (List.nodup_cons.mp nd).1 (by simp [names] at h ⊢; exact .inl h)
    have q : tag y.gap ∉ tags tag u := by
      intro h
      exact (List.nodup_cons.mp labels).1 (by simp [tags] at h ⊢; exact .inl h)
    have hn := move_head _ _ (x.name :: names v) f
    have ht := move_head _ _ (tag g :: tags tag v) q
    simp only [names,tags,List.length_map] at hn ht
    simp only [weight,names,tags,signs,List.map_append,List.map_cons,
      List.countP_append,List.countP_cons]
    omega
  | @neg x y g r u v diff =>
    have f : y.name ∉ names u ++ [x.name] := by
      intro h
      apply (List.nodup_cons.mp nd).1
      simp only [names,List.map_append,List.map_cons,List.mem_append,List.mem_cons] at h ⊢
      rcases h with m | m
      · exact .inl m
      · exact .inr (.inl (m.resolve_right (by simp)))
    have q : tag y.gap ∉ tags tag u := by
      intro h
      exact (List.nodup_cons.mp labels).1 (by simp [tags] at h ⊢; exact .inl h)
    have hn := move_head _ _ (names v) f
    have ht := move_head _ _ (tag g :: tags tag v) q
    simp only [names,tags,List.length_append,List.length_singleton,List.length_map,
      List.append_assoc,List.singleton_append] at hn ht
    simp only [weight,names,tags,signs,List.map_append,List.map_cons,
      List.countP_append,List.countP_cons,stable _]
    cases sy : y.sign <;> simp only [Bool.not_false,Bool.not_true,Bool.false_eq_true,↓reduceIte] <;> omega


theorem Turn.tags_perm (m : Turn s b t) (hl : Stable l) (hr : Stable r) :
    Transport l r s t := by
  cases m with
  | top w _ => exact ⟨.rfl,w.tags_perm hr⟩
  | bottom w _ => exact ⟨w.tags_perm hl,.rfl⟩

theorem Turn.unique (m : Turn s b t) (hl : Stable l) (hr : Stable r) (nd : Unique l r s) :
    Unique l r t := (m.tags_perm hl hr).unique nd

theorem Turn.parity (m : Turn s b t) (v : Valid s) (hl : Stable l) (hr : Stable r)
    (nd : Unique l r s) : I l r s = I l r t := by
  have step : Move s (b,event s b) t := ⟨m,rfl⟩
  rw [I_eq l r v,I_eq l r (step.valid v)]
  unfold direct
  cases m with
  | top w _ =>
    rw [Nat.add_mod,w.parity hr (v.2.nodup v.1) nd.2,← Nat.add_mod]
  | bottom w _ =>
    rw [Nat.add_mod,w.parity hl v.1 nd.1,← Nat.add_mod]

theorem Path.tags_perm (p : Path s as t) (hl : Stable l) (hr : Stable r) :
    Transport l r s t := by
  induction p with
  | nil => exact .refl _ _ _
  | cons m _ ih => exact (m.1.tags_perm hl hr).trans ih

theorem Path.unique (p : Path s as t) (hl : Stable l) (hr : Stable r) (nd : Unique l r s) :
    Unique l r t := (p.tags_perm hl hr).unique nd

theorem Path.parity (p : Path s as t) (v : Valid s) (hl : Stable l) (hr : Stable r)
    (nd : Unique l r s) : I l r s = I l r t := by
  induction p with
  | nil => rfl
  | cons m _ ih =>
    exact (m.1.parity v hl hr nd).trans (ih (m.valid v) ((m.1.tags_perm hl hr).unique nd))

namespace Parity

private theorem tag_paint (u : Row) (f : Nat → Nat) (d : Nat → Bool) (tag : Tag) :
    tags tag (u.map (paint f d)) = tags tag u := by
  simp [tags,List.map_map,Function.comp_def,paint]

private theorem sign_paint (u : Row) (f : Nat → Nat) (d : Nat → Bool) :
    signs (u.map (paint f d)) % 2 = (signs u + (names u).countP d) % 2 := by
  simp only [signs,names,List.countP_map]
  exact (disagreement u Cell.sign (d ∘ Cell.name)).symm

theorem rename_direct (l r : Tag) (f : Nat → Nat) (d : Nat → Bool)
    (inj : ∀ x y, f x = f y → x = y) (v : Valid s) :
    direct l r s = direct l r (rename f d s) := by
  have names_inv := relabel v.2 v.1 f (fun x _ y _ => inj x y)
  have top := sign_paint s.1 f d
  have bottom := sign_paint s.2 f d
  rw [← v.2.countP_eq d] at bottom
  simp only [direct,weight,rename,names_paint,tag_paint]
  omega

end Parity

theorem Equivalent.tags_perm (h : Equivalent s t) (l r : Tag) : Transport l r s t := by
  obtain ⟨f,d,_,_,rfl⟩ := h
  exact ⟨List.Perm.of_eq (tag_paint _ _ _ _).symm,List.Perm.of_eq (tag_paint _ _ _ _).symm⟩

theorem Equivalent.parity (h : Equivalent s t) (v : Valid s) (l r : Tag) :
    I l r s = I l r t := by
  obtain ⟨f,d,inj,_,rfl⟩ := h
  rw [I_eq l r v,I_eq l r (v.rename inj d)]
  exact rename_direct l r f d inj v

theorem Cost.tags_perm (c : Cost k s t) (hl : Stable l) (hr : Stable r) :
    Transport l r s t := by
  obtain ⟨_,_,p,h,_⟩ := c
  exact (p.tags_perm hl hr).trans (h.tags_perm _ _)

theorem Cost.unique (c : Cost k s t) (hl : Stable l) (hr : Stable r) (nd : Unique l r s) :
    Unique l r t := (c.tags_perm hl hr).unique nd

theorem Cost.parity (c : Cost k s t) (v : Valid s) (hl : Stable l) (hr : Stable r)
    (nd : Unique l r s) : I l r s = I l r t := by
  obtain ⟨_,_,p,h,_⟩ := c
  exact (p.parity v hl hr nd).trans (h.parity (p.valid v) _ _)

theorem Linked.tags_perm (h : Linked s t) (hl : Stable l) (hr : Stable r) :
    Transport l r s t := by
  induction h with
  | refl => exact .refl _ _ _
  | edge _ _ c => exact c.tags_perm hl hr
  | symm _ ih => exact ih.symm
  | trans _ _ ih jh => exact ih.trans jh

theorem Linked.unique (h : Linked s t) (hl : Stable l) (hr : Stable r) (nd : Unique l r s) :
    Unique l r t := (h.tags_perm hl hr).unique nd

/-- The zigzag used in §6.5 preserves equation (5) in either direction,
    including sign changes and renaming of the internal variables. -/
theorem Linked.parity (h : Linked s t) (hl : Stable l) (hr : Stable r)
    (nd : Unique l r s) : I l r s = I l r t := by
  induction h with
  | refl => rfl
  | edge good _ c => exact c.parity good.1 hl hr nd
  | symm h ih => exact (ih (h.symm.unique hl hr nd)).symm
  | trans h _ ih jh => exact (ih nd).trans (jh (h.unique hl hr nd))

end Qwe.Rauzy
