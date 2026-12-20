import Qwe.NearTriple

/-! The order and triple tests used below descend along signed row
embeddings. No assertion about the rank of the smaller system is needed. -/
namespace Qwe.Rauzy.Near
open Select Promote
variable {s t : State} {i j k x y z : Nat} {f : Nat → Nat}

structure View (s : State) (i j : Nat) : Prop where
  ok : Proper s
  cl : Clear s
  sh : Shape s i j
  ord : Ordered s
  triple : ∀ {k x y z}, Middle k →
    Slot s i j k x → Slot s i j k y → Slot s i j k z →
    U s x < U s y → U s y < U s z →
    ((V s x < V s z ∧ V s z < V s y) ∨ (V s y < V s x ∧ V s x < V s z)) → False

theorem Context.view (c : Context s i j) : View s i j :=
  ⟨c.ok,c.cl,c.sh,ordered c.ok c.hi c.far c.cl,c.triple⟩

theorem Context.descend {a b} (c : Context t a b) (e : Emb s t f)
    (v : Proper s) (cl : Clear s) (sh : Shape s i j) : View s i j := by
  have h : Context t (f i) (f j) := ⟨c.ok,c.hi,c.far,c.cl,e.shape v sh⟩
  refine ⟨v,cl,sh,ordered_of_emb v e c.view.ord,?_⟩
  intro k x y z mid u w r xy yz bad
  have send {n : Nat} (m : Slot s i j k n) : Slot t (f i) (f j) k (f n) :=
    ⟨e.other m.1,(band_embed e sh m.1).trans m.2⟩
  exact h.triple mid (send u) (send w) (send r) ((e.u u.1.1 w.1.1).mpr xy)
    ((e.u w.1.1 r.1.1).mpr yz) (by
      rw [e.v u.1.1 r.1.1,e.v r.1.1 w.1.1,e.v w.1.1 u.1.1]; exact bad)

namespace View
theorem rel (c : View s i j) {l : Nat} (m : Slot s i j k x) (n : Slot s i j l y) :
    RegularPair s k l x y := by
  have h := c.ord i j c.sh x y m.1 n.1
  rwa [m.2,n.2] at h

theorem left (c : View s i j) : Slot s i j 2 i := ⟨c.sh.one.1,by simp [band]⟩

theorem right (c : View s i j) : Slot s i j 4 j := by
  have ne : j ≠ i := by have := c.sh.up; rintro rfl; omega
  exact ⟨c.sh.two.1,by simp [band,ne]⟩

theorem inner (c : View s i j) (o : Other s x) :
    U s (X s) < U s x ∧ U s x < U s (Y s) ∧ V s (Y s) < V s x ∧ V s x < V s (X s) := by
  have := u_zero c.ok
  have := v_zero c.ok
  have := u_ne o.1 (x_mem c.ok) o.2.1
  have := v_ne c.ok o.1 (y_mem c.ok) o.2.2
  have := u_ne o.1 (y_mem c.ok) o.2.2
  have := v_ne c.ok o.1 (x_mem c.ok) o.2.1
  have := c.cl.1 x o.1
  have := c.cl.2 x o.1
  omega
end View
end Qwe.Rauzy.Near
