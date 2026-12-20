import Qwe.NearChains
import Qwe.FiniteVisible
import Qwe.SelfProject
/-! Preparing a state for the representative argument. The cost of
preparation is charged on both sides. The radius at the end can be made
arbitrarily large by increasing the second radius at the start. -/
namespace Qwe.Rauzy.Near
open Select Promote Marked
variable {s t root : State} {i j k x y a b : Nat}

namespace View

theorem reverse (c : View s i j) (r : Reduced s)
    (p : Slot s i j k x) (q : Slot s i j k y) (up : U s x < U s y) :
    k ≠ 2 ∧ k ≠ 4 ∧ V s y < V s x := by
  have nz : k ≠ 2 ∧ k ≠ 4 := by
    apply Classical.byContradiction
    intro h
    obtain ⟨z,_,e⟩ := c.minus_chain (by omega) p q up
    exact r.1 _ _ e
  have ne : x ≠ y := by rintro rfl; omega
  have := v_ne c.ok p.1.1 q.1.1 ne
  refine ⟨nz.1,nz.2,?_⟩
  apply Classical.byContradiction
  intro n
  have same : Same s x y := by unfold Same; omega
  exact ne (c.class_singleton r nz (in_family p) (in_family q) same)

theorem singleton (c : View s i j) (r : Reduced s) (h : ¬Middle k)
    (p : Slot s i j k x) (q : Slot s i j k y) : x = y := by
  have b : k ≤ 6 := p.2 ▸ band_bound s i j x
  unfold Middle at h
  have stop {u w} (l : Slot s i j k u) (m : Slot s i j k w) (lt : U s u < U s w) :
      False := by
    have := c.reverse r l m lt
    have := (c.rel l m).2.2.2 rfl lt |>.1 (by omega)
    omega
  apply Classical.byContradiction
  intro n
  rcases Nat.lt_or_gt_of_ne (u_ne p.1.1 q.1.1 n) with h|h
  · exact stop p q h
  exact stop q p h

theorem no_end (c : View s i j) (r : Reduced s) (p : Slot s i j 6 x) : False := by
  have h := c.inner p.1
  have up : U s (Y s) = U s x + 1 := by
    apply Classical.byContradiction
    intro n
    obtain ⟨z,o,e⟩ := c.nextU p.1 (by omega)
    have l := (c.rel p (show Slot s i j (band s i j z) z from ⟨o,rfl⟩)).2.1 (by omega)
    have g := c.singleton r (by unfold Middle; omega) p ⟨o,Nat.le_antisymm (band_bound ..) l⟩
    rw [g] at e; omega
  have dn : V s (X s) = V s x + 1 := by
    apply Classical.byContradiction
    intro n
    obtain ⟨z,o,e⟩ := c.nextV (x := x) (by omega)
    have l := (c.rel p (show Slot s i j (band s i j z) z from ⟨o,rfl⟩)).2.2.1 (by omega)
    have h6 : band s i j z = 6 := by
      have := band_bound s i j z
      unfold lower at l; grind
    have g := c.singleton r (by unfold Middle; omega) p ⟨o,h6⟩
    rw [g] at e; omega
  exact r.2 x ⟨p.1,fun n => by have := (c.rel p p).1.mp n; omega,up,dn⟩

theorem clique (c : View s i j) (r : Reduced s) : Clique s i j := by
  refine ⟨c.ord,?_,fun _ _ => c.singleton r (by unfold Middle; omega),
    fun _ p => c.singleton r (by unfold Middle; omega) p c.left,
    fun _ p => c.singleton r (by unfold Middle; omega) p c.right,
    fun _ _ _ _ p q lt => (c.reverse r p q lt).2.2⟩
  intro x m
  have := band_bound s i j x
  have : band s i j x ≠ 6 := fun eq => c.no_end r ⟨m,eq⟩
  omega
end View

theorem Context.clique (c : Context s i j) (r : Reduced s) : Clique s i j := c.view.clique r

theorem clique_of_embedding {f a b} (c : Context t a b) (e : Emb s t f)
    (v : Proper s) (cl : Clear s) (sh : Shape s i j) (r : Reduced s) : Clique s i j :=
  (c.descend e v cl sh).clique r

def prepCost (a : Nat) := a + SmallSize.bound 4 + SmallSize.bound 5 * 2

theorem enter (v : Proper s) (h : four s) :
    ∃ t, Proper t ∧ Clear t ∧ Base t ∧
      Cost ((SmallSize.bound 4 + SmallSize.bound 5 * 2)*s.1.length) s t ∧
      Cost ((SmallSize.bound 4 + SmallSize.bound 5 * 2)*s.1.length) t s := by
  obtain ⟨w,d,_,_,p,out,back,irr,ro,rb⟩ := lift_visit h v.1 v.2.2
  have vw : Valid w := p.valid P_proper.1
  have vu : Proper (expandState d w) := ⟨out.valid v.1,out.distinct v.2.1,irr⟩
  have seen : VisibleP P := ⟨fun _ => true,⟨_,_,rfl,rfl⟩,⟨_,_,rfl,rfl⟩,Equivalent.refl _⟩
  have start := base_of_visible vu ((seen.bare p).expand vw vu.1)
  obtain ⟨t,_,_,go,ret,vt,cl,b,lg,lr⟩ := clear_both vu start
  have cap : SmallSize.bound 5 * tails (expandState d w) ≤ SmallSize.bound 5 * 2 * s.1.length := by
    rw [out.length,Nat.mul_assoc]; exact Nat.mul_le_mul_left _ (tails_bound vu)
  have size : SmallSize.bound 4 ≤ SmallSize.bound 4 * s.1.length :=
    Nat.le_mul_of_pos_right _ (positive v)
  rw [Nat.add_mul]
  exact ⟨t,vt,cl,b,((Cost.of_path out).trans (Cost.of_path go)).mono (by omega),
    ((Cost.of_path ret).trans (Cost.of_path back)).mono (by omega)⟩

theorem prepare {le : a ≤ b} (budget : fiveCost + 12 + prepCost a ≤ b)
    (hi : 6 ≤ mu root) (reg : Region root s) (h : (geometry a b le).X s)
    (avoid : ¬(geometry a b le).Yplus s) :
    ∃ t i j, Region root t ∧ Context t i j ∧
      Cost (prepCost a * root.1.length) s t ∧ Cost (prepCost a * root.1.length) t s := by
  obtain ⟨z,vz,f,go,back⟩ := h
  change Cost (a*s.1.length) s z at go
  change Cost (a*s.1.length) z s at back
  obtain ⟨t,vt,cl,⟨i,j,sh⟩,p,q⟩ := enter vz f
  have len := length go
  rw [←len] at p q
  have out : Cost (prepCost a*s.1.length) s t :=
    (go.trans p).mono (by simp only [prepCost,Nat.add_mul]; omega)
  have ret : Cost (prepCost a*s.1.length) t s :=
    (q.trans back).mono (by simp only [prepCost,Nat.add_mul]; omega)
  have link := reg.2.2.trans (.edge reg.1 vt out)
  have far : Far t := by
    rintro ⟨u,vu,m,y⟩
    rw [←length out] at y
    exact avoid ⟨u,vu,m,(y.trans ret).mono (by rw [←Nat.add_mul]; exact Nat.mul_le_mul_right _ budget)⟩
  rw [reg.2.1] at out ret
  exact ⟨t,i,j,⟨vt,(length out).symm.trans reg.2.1,link⟩,⟨vt,high link hi,far,cl,sh⟩,out,ret⟩

end Qwe.Rauzy.Near
