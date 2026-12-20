import Qwe.NearView

/-! Row order on a cleared four-marked state. The forbidden triples force
the positive names in each middle slot to form a reversed sequence of
common chains. The test below also handles negative chains and the root. -/
namespace Qwe.Rauzy.Near
open Select Promote Marked
variable {s : State} {i j k x y z : Nat}

def Twin (s : State) (x y : Nat) :=
  Other s x ∧ Other s y ∧ U s y = U s x + 1 ∧
  ((¬Neg s x ∧ ¬Neg s y ∧ V s y = V s x + 1) ∨
   (Neg s x ∧ Neg s y ∧ V s x = V s y + 1))

def EndTwin (s : State) (x : Nat) :=
  Other s x ∧ ¬Neg s x ∧ U s (Y s) = U s x + 1 ∧ V s (X s) = V s x + 1

def Reduced (s : State) := (∀ x y, ¬Twin s x y) ∧ (∀ x, ¬EndTwin s x)

def Clique (s : State) (i j : Nat) :=
  Ordered s ∧
  (∀ x, Other s x → band s i j x ≤ 5) ∧
  (∀ x y, Slot s i j 0 x → Slot s i j 0 y → x = y) ∧
  (∀ x, Slot s i j 2 x → x = i) ∧ (∀ x, Slot s i j 4 x → x = j) ∧
  (∀ k x y, Middle k → Slot s i j k x → Slot s i j k y →
    U s x < U s y → V s y < V s x)

theorem band_bound (s : State) (i j x : Nat) : band s i j x ≤ 6 := by
  unfold band; repeat' first | split | decide

private theorem lower_injective {k l : Nat} (eq : lower k = lower l) : k = l := by
  unfold lower at eq; grind

namespace View
theorem nextU (c : View s i j) (_mx : Other s x) (lt : U s x + 1 < U s (Y s)) :
    ∃ z, Other s z ∧ U s z = U s x + 1 := by
  have le : U s x + 1 < (names s.1).length :=
    Nat.lt_trans lt (List.idxOf_lt_length_of_mem (y_mem c.ok))
  let z := (names s.1)[U s x + 1]
  have e : U s z = U s x + 1 := c.ok.1.1.idxOf_getElem _ le
  refine ⟨z,⟨List.getElem_mem _,?_,?_⟩,e⟩ <;> intro h <;> rw [h] at e
  · have := u_zero c.ok; omega
  · omega

theorem nextV (c : View s i j) (lt : V s x + 1 < V s (X s)) :
    ∃ z, Other s z ∧ V s z = V s x + 1 := by
  have le : V s x + 1 < (names s.2).length :=
    Nat.lt_trans lt (List.idxOf_lt_length_of_mem (c.ok.1.2.mem_iff.mp (x_mem c.ok)))
  let z := (names s.2)[V s x + 1]
  have e : V s z = V s x + 1 := (c.ok.1.2.nodup_iff.mp c.ok.1.1).idxOf_getElem _ le
  refine ⟨z,⟨c.ok.1.2.mem_iff.mpr (List.getElem_mem _),?_,?_⟩,e⟩ <;>
    intro h <;> rw [h] at e
  · omega
  · have := v_zero c.ok; omega

theorem top_inside (c : View s i j) (a : Slot s i j k x) (b : Slot s i j k y)
    (o : Other s z) (l : U s x < U s z) (r : U s z < U s y) : Slot s i j k z := by
  have m : Slot s i j (band s i j z) z := ⟨o,rfl⟩
  exact ⟨o,Nat.le_antisymm ((c.rel m b).2.1 r) ((c.rel a m).2.1 l)⟩

theorem bot_inside (c : View s i j) (a : Slot s i j k x) (b : Slot s i j k y)
    (o : Other s z) (l : V s x < V s z) (r : V s z < V s y) : Slot s i j k z := by
  have m : Slot s i j (band s i j z) z := ⟨o,rfl⟩
  exact ⟨o,lower_injective (Nat.le_antisymm ((c.rel m b).2.2.1 r) ((c.rel a m).2.2.1 l))⟩

/-- For any middle slot this is all of J₃, not just that slot.
For the two outer slots the same argument applies to that slot alone. -/
def Family (s : State) (i j k x : Nat) :=
  Other s x ∧ (if k = 1 ∨ k = 3 ∨ k = 5 then Middle (band s i j x) else band s i j x = k)

/-- Equality or noncrossing, expressed by agreement of both comparisons. -/
def Same (s : State) (x y : Nat) :=
  (U s x < U s y ↔ V s x < V s y) ∧ (U s y < U s x ↔ V s y < V s x)

theorem in_family (a : Slot s i j k x) : Family s i j k x := by
  refine ⟨a.1,?_⟩
  rw [a.2]
  split
  · unfold Middle; assumption
  · rfl

/-- Different path pairs reverse their order. -/
theorem same_pair (c : View s i j) (a : Family s i j k x) (b : Family s i j k y)
    (h : Same s x y) : band s i j x = band s i j y := by
  have step {u v} (hu : Family s i j k u) (hv : Family s i j k v)
      (lt : U s u < U s v) (lt' : V s u < V s v) :
      band s i j u = band s i j v := by
    have r := c.rel (k := band s i j u) (l := band s i j v) ⟨hu.1,rfl⟩ ⟨hv.1,rfl⟩
    have one := r.2.1 lt
    have two := r.2.2.1 lt'
    have p := hu.2
    have q := hv.2
    by_cases m : k = 1 ∨ k = 3 ∨ k = 5
    · rw [ite_eq_left m] at p q
      unfold Middle at p q
      unfold lower at two
      grind
    · rw [ite_eq_right m] at p q
      exact p.trans q.symm
  by_cases eq : x = y
  · rw [eq]
  rcases Nat.lt_or_gt_of_ne (u_ne a.1.1 b.1.1 eq) with l|l
  · exact step a b l (h.1.mp l)
  · exact (step b a l (h.2.mp l)).symm

/-- If x,y and y,z agree in order, reversing x,z would create a
triple with precisely one crossing. -/
theorem same_trans (c : View s i j) (nz : k ≠ 2 ∧ k ≠ 4)
    (a : Family s i j k x) (b : Family s i j k y) (d : Family s i j k z)
    (ab : Same s x y) (bd : Same s y z) : Same s x z := by
  have avoid {u v w} (p : Family s i j k u) (q : Family s i j k v)
      (r : Family s i j k w) (pq : Same s u v) (qr : Same s v w)
      (l : U s u < U s w) (t : V s w < V s u) : False := by
    have eq := c.same_pair p q pq
    have eq' := c.same_pair q r qr
    let n := band s i j u
    have P : Slot s i j n u := ⟨p.1,rfl⟩
    have Q : Slot s i j n v := ⟨q.1,eq.symm⟩
    have R : Slot s i j n w := ⟨r.1,(eq.trans eq').symm⟩
    have mid : Middle n := by
      have h := p.2
      split at h
      · exact h
      next no =>
        have no' : ¬Middle n := by rw [show n = k from h]; exact no
        have bound : n ≤ 6 := band_bound ..
        have nk : n = k := h
        unfold Middle at no'
        have := (c.rel P R).2.2.2 rfl l |>.1 (by omega)
        omega
    have ne : u ≠ v := by
      intro e; subst v
      exact Nat.lt_asymm t (qr.1.mp l)
    have ne' : v ≠ w := by
      intro e; subst v
      exact Nat.lt_asymm t (pq.1.mp l)
    have := u_ne p.1.1 q.1.1 ne
    have := u_ne q.1.1 r.1.1 ne'
    by_cases h : U s v < U s u
    · exact c.triple mid Q P R h l (.inl ⟨qr.1.mp (by omega),t⟩)
    have lt := pq.1.mp (by omega)
    have hi := qr.2.mpr (by omega)
    exact c.triple mid P R Q l hi (.inr ⟨t,lt⟩)
  have rev : Same s z y := ⟨bd.2,bd.1⟩
  have rev' : Same s y x := ⟨ab.2,ab.1⟩
  by_cases e : x = z
  · subst z; simp [Same]
  have := u_ne a.1.1 d.1.1 e
  have := v_ne c.ok a.1.1 d.1.1 e
  rcases Nat.lt_or_gt_of_ne (u_ne a.1.1 d.1.1 e) with l|l
  · have : ¬V s z < V s x := avoid a b d ab bd l
    unfold Same; omega
  · have : ¬V s x < V s z := avoid d b a rev rev' l
    unfold Same; omega

theorem noncrossing_equivalence (c : View s i j) (nz : k ≠ 2 ∧ k ≠ 4) :
    Equivalence (fun a b : {x // Family s i j k x} => Same s a.val b.val) :=
  ⟨fun _ => by simp [Same],fun h => ⟨h.2,h.1⟩,
    fun {a b d} => c.same_trans nz a.property b.property d.property⟩

/-- In either order, the whole interval between two class members belongs
to that class. An outsider would reverse both comparisons. -/
theorem class_interval (c : View s i j) (nz : k ≠ 2 ∧ k ≠ 4)
    (a : Slot s i j k x) (b : Slot s i j k y) (ab : Same s x y)
    (m : Other s z)
    (between : (U s x < U s z ∧ U s z < U s y) ∨
      (V s x < V s z ∧ V s z < V s y)) :
    Slot s i j k z ∧ Same s x z ∧ Same s z y := by
  have t : Slot s i j k z := by
    rcases between with h|h
    · exact c.top_inside a b m h.1 h.2
    · exact c.bot_inside a b m h.1 h.2
  let p : {u // Family s i j k u} := ⟨x,in_family a⟩
  let q : {u // Family s i j k u} := ⟨y,in_family b⟩
  let w : {u // Family s i j k u} := ⟨z,in_family t⟩
  have e := c.noncrossing_equivalence nz
  have left : Same s x z := by
    apply Classical.byContradiction
    intro no
    have no' : ¬Same s z y := fun h =>
      no (e.trans (x := p) (y := q) (z := w) ab ⟨h.2,h.1⟩)
    have xz : x ≠ z := by rintro rfl; omega
    have yz : y ≠ z := by rintro rfl; omega
    have := u_ne a.1.1 m.1 xz
    have := u_ne b.1.1 m.1 yz
    have := v_ne c.ok a.1.1 m.1 xz
    have := v_ne c.ok b.1.1 m.1 yz
    unfold Same at ab no no'
    omega
  exact ⟨t,left,e.trans (x := w) (y := p) (z := q) ⟨left.2,left.1⟩ ab⟩

/-- Two members of a nonsingleton class give consecutive members in
both lists, hence a parallel pair. -/
theorem class_parallel (c : View s i j) (nz : k ≠ 2 ∧ k ≠ 4)
    (a : Slot s i j k x) (b : Slot s i j k y)
    (up : U s x < U s y) (ab : Same s x y) :
    ∃ z, Slot s i j k z ∧ Twin s x z := by
  have pos {w} (e : Slot s i j k w) : ¬Neg s w := by
    intro n; have := (c.rel e e).1.mp n; omega
  obtain ⟨z,m,step⟩ := c.nextU a.1 (by have := c.inner b.1; omega)
  have info : Slot s i j k z ∧ Same s x z := by
    by_cases eq : z = y
    · subst z; exact ⟨b,ab⟩
    have := u_ne m.1 b.1.1 eq
    obtain ⟨t,h,_⟩ := c.class_interval nz a b ab m (.inl ⟨by omega,by omega⟩)
    exact ⟨t,h⟩
  refine ⟨z,info.1,a.1,m,step,.inl ⟨pos a,pos info.1,?_⟩⟩
  have l := info.2.1.mp (by omega)
  by_cases e : V s z = V s x + 1
  · exact e
  obtain ⟨w,o,n⟩ := c.nextV (x := x) (by have := c.inner m; omega)
  obtain ⟨_,p,q⟩ := c.class_interval nz a info.1 info.2 o (.inr ⟨by omega,by omega⟩)
  have := p.1.mpr (by omega)
  have := q.1.mpr (by omega)
  omega

theorem class_singleton (c : View s i j) (r : Reduced s) (nz : k ≠ 2 ∧ k ≠ 4)
    (a : Family s i j k x) (b : Family s i j k y) (ab : Same s x y) : x = y := by
  have eq := c.same_pair a b ab
  have p : Slot s i j (band s i j x) x := ⟨a.1,rfl⟩
  have q : Slot s i j (band s i j x) y := ⟨b.1,eq.symm⟩
  have m : band s i j x ≠ 2 ∧ band s i j x ≠ 4 := by
    have h := a.2
    split at h
    · unfold Middle at h; omega
    · omega
  apply Classical.byContradiction
  intro ne
  rcases Nat.lt_or_gt_of_ne (u_ne a.1.1 b.1.1 ne) with l|l
  · obtain ⟨z,_,t⟩ := c.class_parallel m p q l ab
    exact r.1 _ _ t
  · obtain ⟨z,_,t⟩ := c.class_parallel m q p l ⟨ab.2,ab.1⟩
    exact r.1 _ _ t

theorem minus_chain (c : View s i j) (h : k = 2 ∨ k = 4)
    (a : Slot s i j k x) (b : Slot s i j k y) (up : U s x < U s y) :
    ∃ z, Slot s i j k z ∧ Twin s x z := by
  obtain ⟨z,m,step⟩ := c.nextU a.1 (by have := c.inner b.1; omega)
  have t : Slot s i j k z := by
    by_cases eq : z = y
    · rw [eq]; exact b
    have := u_ne m.1 b.1.1 eq
    exact c.top_inside a b m (by omega) (by omega)
  have lt := (c.rel a t).2.2.2 rfl (by omega) |>.2 h
  refine ⟨z,t,a.1,m,step,.inr ⟨(c.rel a a).1.mpr h,(c.rel t t).1.mpr h,?_⟩⟩
  by_cases e : V s x = V s z + 1
  · exact e
  obtain ⟨w,o,n⟩ := c.nextV (x := z) (by have := c.inner a.1; omega)
  have d := c.bot_inside t a o (by omega) (by omega)
  have wx : w ≠ x := by rintro rfl; omega
  have wz : w ≠ z := by rintro rfl; omega
  have := u_ne o.1 a.1.1 wx
  have := u_ne o.1 m.1 wz
  by_cases p : U s w < U s x
  · have := (c.rel d a).2.2.2 rfl p |>.2 h; omega
  have := (c.rel t d).2.2.2 rfl (by omega) |>.2 h; omega

end View
end Qwe.Rauzy.Near
