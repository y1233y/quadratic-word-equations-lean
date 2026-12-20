import Qwe.Parity

/-! §6.1, equation (5). The interleaved row puts gap numbers after
all name numbers in the comparison order. It has one mixed inversion
for each pair of positions, the same contribution in either row. -/
namespace Qwe.Rauzy
open Parity
namespace Alternating
variable {u v w : Row} {M : Nat} {l : Tag}

def weave (M : Nat) (l : Tag) (u : Row) :=
  u.flatMap fun x => [x.name,M+l x.gap]

def mixed : Nat → Nat
  | 0 => 0
  | n+1 => n + mixed n

def Below (M : Nat) (u : Row) := ∀ i ∈ names u, i < M

private theorem name_count {j : Nat} (lt : j < M) :
    (weave M l u).countP (fun i => decide (i < j)) =
    (names u).countP (fun i => decide (i < j)) := by
  induction u with
  | nil => rfl
  | cons x u ih =>
    have no : ¬ M + l x.gap < j := by omega
    simp only [weave,names,List.flatMap_cons,List.map_cons,List.cons_append,List.nil_append,
      List.countP_cons,no,decide_false,Bool.false_eq_true,↓reduceIte,Nat.add_zero] at ih ⊢
    rw [ih]

private theorem gap_count (j : Nat) (low : Below M u) :
    (weave M l u).countP (fun i => decide (i < M+j)) =
    (tags l u).countP (fun i => decide (i < j)) + u.length := by
  induction u with
  | nil => rfl
  | cons x u ih =>
    have lt : x.name < M+j := Nat.lt_of_lt_of_le (low _ List.mem_cons_self) (by omega)
    have tail := ih (fun i h => low i (List.mem_cons_of_mem _ h))
    simp only [weave,tags,List.flatMap_cons,List.map_cons,List.cons_append,List.nil_append,
      List.countP_cons,lt,decide_true,↓reduceIte,Nat.add_lt_add_iff_left,List.length_cons] at tail ⊢
    omega

theorem interleaving (low : Below M u) :
    inv (weave M l u) = inv (names u) + inv (tags l u) + mixed u.length := by
  induction u with
  | nil => rfl
  | cons x u ih =>
    have tail : Below M u := fun i h => low i (List.mem_cons_of_mem _ h)
    have lt := low x.name List.mem_cons_self
    have no : ¬ M + l x.gap < x.name := by omega
    change inv (x.name :: (M + l x.gap) :: weave M l u) =
      inv (x.name :: names u) + inv (l x.gap :: tags l u) + mixed (u.length+1)
    rw [inv,inv,inv,inv,mixed,List.countP_cons,name_count lt,gap_count _ tail,ih tail]
    simp only [no,decide_false,Bool.false_eq_true,↓reduceIte]
    omega

theorem pair (x y : Nat) (p q : List Nat) (ne : x ≠ y) (fx : x ∉ p) (fy : y ∉ p) :
    inv (x::y::(p++q)) % 2 = inv (p++x::y::q) % 2 := by
  have h := move_head x (y::p) q (by simp [ne,fx])
  have k := move_head y (p++[x]) q (by simp [Ne.symm ne,fy])
  simp only [List.cons_append,List.append_assoc,List.nil_append,List.length_cons,
    List.length_append,List.length_nil] at h k
  omega

theorem reverse_pair (x y : Nat) (p q : List Nat) (ne : x ≠ y) (fx : x ∉ p) (fy : y ∉ p) :
    (inv (x::y::(p++q)) + 1) % 2 = inv (p++y::x::q) % 2 := by
  have h := move_head x [y] (p++q) (by simp [ne])
  have k := pair y x p q ne.symm fy fx
  simp only [List.singleton_append,List.length_singleton] at h
  omega

private theorem absent {x : Cell} (lo : Below M u) (lt : x.name < M)
    (a : x.name ∉ names u) (b : l x.gap ∉ tags l u) :
    x.name ∉ weave M l u ∧ M+l x.gap ∉ weave M l u := by
  constructor <;> intro e <;> obtain ⟨c,mem,h⟩ := List.mem_flatMap.mp e <;>
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  · have eq : c.name = x.name := by omega
    exact a (List.mem_map.mpr ⟨c,mem,eq⟩)
  have low := lo c.name (List.mem_map_of_mem mem)
  have eq : l c.gap = l x.gap := by omega
  exact b (List.mem_map.mpr ⟨c,mem,eq⟩)

theorem block (move : Win w u v) (stable : Stable l) (nd : (names u).Nodup)
    (labs : (tags l u).Nodup) (lo : Below M u) :
    (inv (weave M l u) + signs u) % 2 = (inv (weave M l v) + signs v) % 2 := by
  cases move with
  | @pos x y g r p q diff =>
    have lt := lo y.name List.mem_cons_self
    have sub : names p ⊆ names (y :: (p ++ ⟨x.name,x.sign,g⟩ :: q)) :=
      fun {_} i => List.mem_cons_of_mem _ (by simp [names] at i ⊢; exact .inl i)
    obtain ⟨a,b⟩ := absent (l := l) (u := p) (x := y) (fun i h => lo i (sub h)) lt
      (fun m => (List.nodup_cons.mp nd).1 (by simp [names] at m ⊢; exact .inl m))
      (fun m => (List.nodup_cons.mp labs).1 (by simp [tags] at m ⊢; exact .inl m))
    have same := pair y.name (M+l y.gap) (weave M l p)
      (x.name :: (M+l g) :: weave M l q) (by omega) a b
    simp only [weave,List.flatMap_cons,List.flatMap_append,List.cons_append,List.nil_append,
      signs,List.countP_append,List.countP_cons] at same ⊢
    omega
  | @neg x y g r p q diff =>
    have lt := lo y.name List.mem_cons_self
    have sub : names p ⊆ names (y :: (p ++ ⟨x.name,!x.sign,g⟩ :: q)) :=
      fun {_} i => List.mem_cons_of_mem _ (by simp [names] at i ⊢; exact .inl i)
    obtain ⟨a,b⟩ := absent (l := l) (u := p) (x := y) (fun i h => lo i (sub h)) lt
      (fun m => (List.nodup_cons.mp nd).1 (by simp [names] at m ⊢; exact .inl m))
      (fun m => (List.nodup_cons.mp labs).1 (by simp [tags] at m ⊢; exact .inl m))
    have lx := lo x.name (by simp [names])
    have flip := reverse_pair y.name (M+l y.gap) (weave M l p ++ [x.name])
      ((M+l g) :: weave M l q) (by omega) (by simp [a,diff.symm])
      (by simp [b,show M+l y.gap ≠ x.name by omega])
    simp only [weave,List.flatMap_cons,List.flatMap_append,List.cons_append,List.nil_append,
      List.append_assoc,signs,List.countP_append,List.countP_cons,stable _] at flip ⊢
    cases sy : y.sign <;> simp only [Bool.not_false,Bool.not_true,Bool.false_eq_true,
      ↓reduceIte] <;> omega

end Alternating

variable {l r : Tag} {s t : State} {b : Bool} {as : List Act} {k : Nat}

theorem Win.interleaved {u v w : Row} (m : Win u v w) (stable : Stable l)
    (nd : (names v).Nodup) (labels : (tags l v).Nodup) :
    weight l v % 2 = weight l w % 2 := by
  let M := (names v).sum + 1
  have low : Alternating.Below M v := by
    intro i mem
    have aux (xs : List Nat) (mem : i ∈ xs) : i ≤ xs.sum := by
      induction xs with
      | nil => cases mem
      | cons x xs ih =>
        rw [List.sum_cons]
        rcases List.mem_cons.mp mem with rfl | h
        · exact Nat.le_add_right _ _
        exact Nat.le_trans (ih h) (Nat.le_add_left _ _)
    exact Nat.lt_succ_of_le (aux _ mem)
  have low' : Alternating.Below M w := fun i h => low i (m.order.mem_iff.mpr h)
  have len : v.length = w.length := by simpa [names] using m.order.length_eq
  have same := Alternating.block m stable nd labels low
  rw [Alternating.interleaving low,Alternating.interleaving low',len] at same
  unfold weight
  omega

theorem Turn.interleaved (m : Turn s b t) (v : Valid s) (hl : Stable l) (hr : Stable r)
    (nd : Unique l r s) : I l r s = I l r t := by
  have step : Move s (b,event s b) t := ⟨m,rfl⟩
  rw [I_eq l r v,I_eq l r (step.valid v)]
  unfold direct
  cases m with
  | top w _ =>
    rw [Nat.add_mod,w.interleaved hr (v.2.nodup v.1) nd.2,← Nat.add_mod]
  | bottom w _ =>
    rw [Nat.add_mod,w.interleaved hl v.1 nd.1,← Nat.add_mod]

theorem Path.interleaved (p : Path s as t) (v : Valid s) (hl : Stable l) (hr : Stable r)
    (nd : Unique l r s) : I l r s = I l r t := by
  induction p with
  | nil => rfl
  | cons m _ ih =>
    exact (m.1.interleaved v hl hr nd).trans (ih (m.valid v) ((m.1.tags_perm hl hr).unique nd))

theorem Cost.interleaved (c : Cost k s t) (v : Valid s) (hl : Stable l) (hr : Stable r)
    (nd : Unique l r s) : I l r s = I l r t := by
  obtain ⟨_,_,p,h,_⟩ := c
  exact (p.interleaved v hl hr nd).trans (h.parity (p.valid v) _ _)

theorem Linked.interleaved (h : Linked s t) (hl : Stable l) (hr : Stable r)
    (nd : Unique l r s) : I l r s = I l r t := by
  induction h with
  | refl => rfl
  | edge good _ c => exact c.interleaved good.1 hl hr nd
  | symm h ih => exact (ih (h.symm.unique hl hr nd)).symm
  | trans h _ ih jh => exact (ih nd).trans (jh (h.unique hl hr nd))
end Qwe.Rauzy
