import Qwe.PotentialTransfer
import Qwe.SignedShape

/-!
# Monotonicity of the potential during processing of an equation

An erasure removes a name from both orders. A win by a variable
with no opposing occurrence in the selected equation removes only
the opposing head, which may also remove a name from both orders.
The remaining extension case is an internal transfer.
-/
namespace Qwe.Signed

variable {e f : Row × Row} {s t : Sys}

theorem potential_le (e : Row × Row) : potential e ≤ span e := by
  have h : (order e e.1).length ≤ e.1.length := List.length_filterMap_le _ _
  exact Nat.le_trans (prefixPotential_le _ _) (Nat.le_trans h (Nat.le_add_right _ _))

theorem potential_swap (bal : Balanced (e::s)) : potential e.swap = potential e := by
  simp only [potential, order_swap,Prod.fst_swap,Prod.snd_swap]
  exact prefixPotential_swap bal.order_perm.length_eq

private theorem restrict_order (sub : ∀ x, internal f x = true → internal e x = true)
    (u : Row) : order f u = (order e u).filter (internal f) := by
  unfold order
  rw [List.filter_filterMap]
  have eq : selected (internal f) =
      fun a => (selected (internal e) a).filter (internal f) := by
    funext a
    obtain ⟨x|c,d⟩ := a
    · cases h : internal f x with
      | false => cases h' : internal e x <;> simp [selected,h,h',Option.filter]
      | true => simp [selected,h,sub x h,Option.filter]
    · rfl
  rw [eq]

/-- In a step other than a transfer, both orders are restricted to the
    remaining internal names, with no change to their relative order. -/
def Pruned (e f : Row × Row) : Prop :=
  order f f.1 = (order e e.1).filter (internal f) ∧
  order f f.2 = (order e e.2).filter (internal f)

private theorem prune (sub : ∀ x, internal f x = true → internal e x = true)
    (l : order f f.1 = order f e.1) (r : order f f.2 = order f e.2) :
    Pruned e f :=
  ⟨l.trans (restrict_order sub _),r.trans (restrict_order sub _)⟩

private theorem erase_order {x : Nat} (h : internal f x = false) (u : Row) :
    order f (replaceRow (remove x) u) = order f u := by
  induction u with
  | nil => rfl
  | cons a u ih =>
    rw [replace_cons,remove_token,order_append,ih]
    by_cases eq : a.1 = .var x
    · obtain ⟨sym,d⟩ := a
      change sym = .var x at eq
      subst sym
      simp [order,selected,h]
    · rw [ite_eq_right eq,← order_append]
      rfl

private theorem erase_pruned (e : Row × Row) (x : Nat) :
    Pruned e (replaceRow (remove x) e.1,replaceRow (remove x) e.2) := by
  let f := (replaceRow (remove x) e.1,replaceRow (remove x) e.2)
  have absent : internal f x = false := by simp [f,internal]
  refine prune ?_ (erase_order absent _) (erase_order absent _)
  intro i hi
  by_cases ne : i = x
  · subst i
    change internal f x = true at hi
    rw [absent] at hi
    contradiction
  · simpa [f,internal,ne] using hi

private theorem drop_head {u v : Row} {y : Token} (bal : Balanced ((u,y :: v)::s)) :
    Pruned (u,y::v) (u,v) := by
  refine prune ?_ rfl ?_
  · intro x h
    unfold internal at h ⊢
    rw [decide_eq_true_eq] at h ⊢
    simp only [count_cons] at h ⊢
    omega
  · have skip : selected (internal (u,v)) y = none := by
      obtain ⟨x|c,b⟩ := y
      · have h := bal.bounds x
        rw [L_cons,R_cons,count_cons] at h
        simp [bit] at h
        have hv : count x v = 0 := by omega
        simp [selected,internal,hv]
      · rfl
    change order (u,v) v = order (u,v) (y :: v)
    rw [order,order,List.filterMap_cons,skip]

theorem Move.orders (m : Move e s f t) (bal : Balanced (e::s)) :
    Transfer e f ∨ Pruned e f := by
  induction m with
  | @erase x b u v s =>
    right
    have h := erase_pruned ((.var x,b)::u,v) x
    simpa only [replace_cons,remove_token,↓reduceIte,List.nil_append] using h
  | @cancel a b u v s =>
    right
    apply prune
    · intro x h
      simpa [internal,bit] using h
    · rfl
    · rfl
  | @extend x b y u v s hy =>
    obtain ⟨hu,_,hv⟩ := opposing_bounds bal hy
    by_cases h : count x v = 0
    · rw [replace_free ((zero_iff_free _ _).mp hu), replace_free ((zero_iff_free _ _).mp h)]
      exact .inr (drop_head bal)
    · have m := Move.extend (s := s) (u := u) (v := v) (b := b) hy
      rcases m.shape bal with lt | ⟨_,tr⟩
      · simp only [span,List.length_cons,ext_length] at lt
        omega
      · exact .inl tr
  | flip m ih =>
    have old := bal.flip
    rw [← flip_cons,flip_flip] at old
    rcases ih old with tr | ⟨l,r⟩
    · exact .inl tr.flip
    · exact .inr (by simpa [Pruned] using And.intro r l)

theorem Move.potential (m : Move e s f t) (bal : Balanced (e::s)) :
    Signed.potential f ≤ Signed.potential e := by
  rcases m.orders bal with tr | ⟨l,r⟩
  · exact tr.potential
  · rw [Signed.potential,l,r]
    exact prefixPotential_filter _ _ _

theorem Move.common (m : Move e s f t) (bal : Balanced (e::s))
    (len : (order e e.1).length = (order f f.1).length) {k : Nat}
    (old : Common (order e e.1) (order e e.2) k) :
    Common (order f f.1) (order f f.2) k := by
  rcases m.orders bal with tr | ⟨l,r⟩
  · exact tr.common old
  · have left : (order f f.1).Sublist (order e e.1) := by rw [l]; exact List.filter_sublist
    have right : (order f f.2).Sublist (order e e.2) := by rw [r]; exact List.filter_sublist
    have len' := (m.balanced bal).order_perm.length_eq.symm.trans
      (len.symm.trans bal.order_perm.length_eq)
    rw [left.eq_of_length len.symm,right.eq_of_length len']
    exact old

theorem Move.potential_lt (m : Move e s f t) (bal : Balanced (e::s))
    (len : (order e e.1).length = (order f f.1).length) {k : Nat}
    (bound : k ≤ (order e e.1).length)
    (old : ¬Common (order e e.1) (order e e.2) k)
    (new : Common (order f f.1) (order f f.2) k) :
    Signed.potential f < Signed.potential e :=
  prefixPotential_strict len (fun _ h => m.common bal len h) bound old new

end Qwe.Signed
