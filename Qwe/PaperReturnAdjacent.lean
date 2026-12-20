import Qwe.PaperReturnParallel

/-! Inside a cell, a consecutive pair in the top order is a
consecutive pair in the bottom order, with the prescribed signs.
This gives the explicit two-letter expansion used in §13. -/
namespace Qwe.Rauzy.Return.Paper
open Select
variable {s t : State} {f : Nat → Nat} {d : Bool} {i j : Nat}

private theorem adjacent_cells {l : Row} (mi : i ∈ names l) (mj : j ∈ names l)
    (next : (names l).idxOf j = (names l).idxOf i + 1) :
    ∃ u x y v, l = u ++ x :: y :: v ∧ x.name = i ∧ y.name = j := by
  unfold names at mi mj next
  have a := List.idxOf_lt_length_of_mem mi
  have b := List.idxOf_lt_length_of_mem mj
  have ix := List.getElem_idxOf a
  have iy := List.getElem_idxOf b
  rw [next] at b
  rw [List.length_map] at a b
  have eq := (List.take_append_drop ((names l).idxOf i) l).symm
  unfold names at eq
  simp only [List.getElem_map,next] at ix iy
  rw [List.drop_eq_getElem_cons a,List.drop_eq_getElem_cons b] at eq
  exact ⟨_,_,_,_,eq,ix,iy⟩

private theorem same_sign {u v : Row} {x y : Cell} (a : (names u).Nodup)
    (b : (names v).Nodup) (p : x ∈ u) (q : y ∈ v) (eq : y.name = x.name) :
    Select.Neg (u,v) x.name ↔ x.sign ≠ y.sign := by
  have hr := signAt_mem b q
  rw [eq] at hr
  simp [Select.Neg,Negative.negative,forget,strip,signAt_mem a p,hr]

private theorem split_at (v : Proper s) (mi : Mem s i) (mj : Mem s j)
    (top : U s j = U s i + 1)
    (bot : (¬Select.Neg s i ∧ ¬Select.Neg s j ∧ V s j = V s i + 1) ∨
           (Select.Neg s i ∧ Select.Neg s j ∧ V s i = V s j + 1)) :
    ∃ x y u w p q z h k, s = Near.split x y u w p q z h k ∧ x.name = i ∧ y.name = j := by
  obtain ⟨u,x,y,w,a,rfl,rfl⟩ := adjacent_cells mi mj top
  have mx : x ∈ s.1 := by rw [a]; simp
  have my : y ∈ s.1 := by rw [a]; simp
  have l := v.1.1
  have r := v.1.2.nodup l
  rcases bot with ⟨nx,ny,e⟩|⟨nx,ny,e⟩
  · obtain ⟨p,z,b,q,f,hz,hb⟩ := adjacent_cells (v.1.2.mem_iff.mp mi) (v.1.2.mem_iff.mp mj) e
    have sx : z.sign = x.sign := by
      have same := same_sign l r mx (show z ∈ s.2 by rw [f]; simp) hz
      exact (Decidable.not_not.mp (mt same.mpr nx)).symm
    have sy : b.sign = y.sign := by
      have same := same_sign l r my (show b ∈ s.2 by rw [f]; simp) hb
      exact (Decidable.not_not.mp (mt same.mpr ny)).symm
    refine ⟨x,y,u,w,p,q,false,z.gap,b.gap,Prod.ext a ?_,rfl,rfl⟩
    rw [f]
    cases z; cases b
    simp_all only [Near.split,Chains.Merge.edge,Shuffle.chain,List.append_assoc,List.cons_append,List.nil_append]
  · obtain ⟨p,b,z,q,f,hb,hz⟩ := adjacent_cells (v.1.2.mem_iff.mp mj) (v.1.2.mem_iff.mp mi) e
    have sx : z.sign = !x.sign := by
      have ne := (same_sign l r mx (show z ∈ s.2 by rw [f]; simp) hz).mp nx
      cases ex : x.sign <;> cases ez : z.sign <;> simp_all only [Bool.not_false,Bool.not_true]
    have sy : b.sign = !y.sign := by
      have ne := (same_sign l r my (show b ∈ s.2 by rw [f]; simp) hb).mp ny
      cases ex : y.sign <;> cases eb : b.sign <;> simp_all only [Bool.not_false,Bool.not_true]
    refine ⟨x,y,u,w,p,q,true,Signed.bar b.gap,z.gap,Prod.ext a ?_,rfl,rfl⟩
    rw [f]
    cases z; cases b
    simp_all only [Near.split,Chains.Merge.edge,Shuffle.chain,List.append_assoc,List.cons_append,List.nil_append,Signed.bar_bar]

namespace Groups

def Injective (s : State) (f : Nat → Nat) :=
  ∀ ⦃i j⦄, Mem s i → Mem s j → f i = f j → i = j

private theorem gapless (v : Proper s) (_a : Mem s i) (b : Mem s j) (lt : V s i < V s j)
    (no : ∀ z, Mem s z → V s i < V s z → V s z < V s j → False) :
    V s j = V s i + 1 := by
  by_cases e : V s j = V s i + 1
  · exact e
  have small : V s i + 1 < (names s.2).length :=
    Nat.lt_trans (by omega : V s i + 1 < V s j)
      (List.idxOf_lt_length_of_mem (v.1.2.mem_iff.mp b))
  let z := (names s.2)[V s i + 1]
  have pos : V s z = V s i + 1 := (v.1.2.nodup v.1.1).idxOf_getElem _ small
  exact False.elim (no z (v.1.2.mem_iff.mpr (List.getElem_mem _)) (by omega) (by omega))

variable (h : Groups s t d f)
include h

private theorem same (a : Mem s i) (b : Mem s j) (eq : f i = f j) :
    Select.Neg s i ↔ Select.Neg s j := by rw [Select.Neg,Select.Neg,h.signs a,h.signs b,eq]

private theorem adjacent_pair (v : Proper s) (rep : ¬Injective s f) :
    ∃ i j, Mem s i ∧ Mem s j ∧ f i = f j ∧ U s j = U s i + 1 := by
  suffices ∀ i j, Mem s i → Mem s j → f i = f j → U s i < U s j →
      ∃ i j, Mem s i ∧ Mem s j ∧ f i = f j ∧ U s j = U s i + 1 by
    apply Classical.byContradiction
    intro none
    apply rep
    intro i j a b eq
    apply Classical.byContradiction
    intro ne
    rcases Nat.lt_or_gt_of_ne (u_ne a b ne) with l|l
    · exact none (this i j a b eq l)
    · exact none (this j i b a eq.symm l)
  intro i j a b eq l
  by_cases e : U s j = U s i + 1
  · exact ⟨_,_,a,b,eq,e⟩
  have small : U s i + 1 < (names s.1).length :=
    Nat.lt_trans (by omega : U s i + 1 < U s j) (List.idxOf_lt_length_of_mem b)
  let z := (names s.1)[U s i + 1]
  have p : U s z = U s i + 1 := v.1.1.idxOf_getElem _ small
  have m : Mem s z := List.getElem_mem _
  exact ⟨i,z,a,m,h.interval a m b false (show U s i < U s z by omega)
    (show U s z < U s j by omega) eq,p⟩

theorem duplicate (v : Proper s) (rep : ¬Injective s f) :
    ∃ x y u w p q z g k, s = Near.split x y u w p q z g k ∧ f x.name = f y.name := by
  obtain ⟨i,j,a,b,eq,up⟩ := h.adjacent_pair v rep
  have ne : i ≠ j := by intro e; subst j; omega
  have ord := h.parallel a b ne eq
  have same := h.same a b eq
  have both : (¬Select.Neg s i ∧ ¬Select.Neg s j ∧ V s j = V s i + 1) ∨
     (Select.Neg s i ∧ Select.Neg s j ∧ V s i = V s j + 1) := by
    unfold Edge at ord
    have sep := v_ne v a b ne
    rcases Nat.lt_or_gt_of_ne sep with l|l
    · have pos : ¬Select.Neg s i := fun n => ord.mpr n (iff_of_true (by omega) l)
      refine .inl ⟨pos,mt same.mpr pos,gapless v a b l ?_⟩
      intro z m e r
      have k := h.interval a m b true e r eq
      have nz : i ≠ z := by intro p; subst z; omega
      have zj : j ≠ z := by intro p; subst z; omega
      have x := h.parallel a m nz k
      have y := h.parallel b m zj (eq.symm.trans k)
      have := u_ne a m nz
      have := u_ne b m zj
      have p := Decidable.not_not.mp (mt x.mp pos)
      have q := Decidable.not_not.mp (mt y.mp (mt same.mpr pos))
      have left := p.mpr e
      have right := mt q.mp (Nat.not_lt_of_ge (Nat.le_of_lt r))
      omega
    · have neg : Select.Neg s i := ord.mp (fun iff => Nat.lt_asymm (iff.mp (by omega)) l)
      refine .inr ⟨neg,same.mp neg,gapless v b a l ?_⟩
      intro z m r e
      have k := h.interval b m a true r e eq.symm
      have nz : i ≠ z := by intro p; subst z; omega
      have zj : j ≠ z := by intro p; subst z; omega
      have x := (h.parallel a m nz (eq.trans k)).mpr neg
      have y := (h.parallel b m zj k).mpr (same.mp neg)
      have := u_ne a m nz
      have := u_ne b m zj
      unfold Edge at x y
      omega
  obtain ⟨x,y,u,w,p,q,z,g,k,e,rfl,rfl⟩ := split_at v a b up both
  exact ⟨_,_,_,_,_,_,_,_,_,e,eq⟩

end Groups

end Qwe.Rauzy.Return.Paper
