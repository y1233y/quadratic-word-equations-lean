import Qwe.InducedRead
import Qwe.InducedTwo
import Qwe.EquivalentExpand
import Qwe.OrderedLift

/-! From the path template of §12 to literal bigger states. The
projected state need not be irreducible. The induction parameter only
controls the number of runs, with no factor for the projection size. -/
namespace Qwe.Rauzy.Return.Induced
open Select Marked
variable {x a t y K : Nat} {o : Option Nat} {ps : Links} {s w : State} {r : Bool}

private theorem lifted {N : Nat} (boundN : N ≤ pathCost K) (v : Proper s) (pr : Projects s w)
    (go_back : ∃ z, VisibleP z ∧ Cost (N*w.1.length) w z ∧ Cost (N*w.1.length) z w) :
    ∃ z, Proper z ∧ VisibleP z ∧ Cost (pathCost K*s.1.length) s z ∧
      Cost (pathCost K*s.1.length) z s := by
  obtain ⟨k,d,_,_,m⟩ := pr
  have bound : N*w.1.length ≤ pathCost K*s.1.length := by
    have le := List.length_filter_le k (names s.1)
    rw [←m.left] at le
    simp only [names,List.length_map] at le
    exact Nat.mul_le_mul boundN le
  obtain ⟨z,vis,⟨as,u,p,e,cap⟩,back⟩ := go_back
  have back' : Cost (N*w.1.length) u w := by
    simpa using e.cost.trans back
  have vu := p.valid m.valid
  obtain ⟨bs,out,eq,_⟩ := m.lift v.1 p
  have big := out.valid v.1
  have back'' := back'.expand vu big (by rw [m.exactRows]; exact v.1)
  rw [m.exactRows] at back''
  have ir : Irred (expandState d u) := by
    obtain ⟨_,_,q,h,_⟩ := back''
    exact q.irred big (h.symm.irred v.2.2)
  exact ⟨_,⟨big,out.distinct v.2.1,ir⟩,(vis.bare e.symm.bare).expand vu big,
    (Cost.of_path out).mono (by rw [eq]; omega),back''.mono bound⟩

private theorem blank_sign (u : State) (i : Nat) : Neg (blank u) i ↔ Neg u i := by
  have eq (l : Row) : signAt (l.map blankCell) = signAt l := by
    funext j
    induction l with
    | nil => rfl
    | cons x l ih => simp [signAt_cons,ih,blankCell]
  simp only [Select.Neg,Negative.negative,forget,strip,blank,eq]

private theorem direct (h : FrameOrder s false x a t y o ps)
    (solution : Solution K) (v : Proper s) :
    ∃ z, Proper z ∧ VisibleP z ∧ Cost (pathCost K*s.1.length) s z ∧
      Cost (pathCost K*s.1.length) z s := by
  let l := top x a t y o ps
  let j := bot x a t y o ps
  have pm : l.Perm j := perm ..
  have hx : X s ∈ l := by rw [show X s = x from h.first.symm]; exact List.mem_cons_self
  have hy : Y s ∈ l := pm.mem_iff.mpr (by rw [show Y s = y from h.second.symm]; exact List.mem_cons_self)
  have eq (i : Nat) : keep s l i = true ↔ i ∈ l := by
    simp only [keep,decide_eq_true_eq,kept,List.mem_cons]
    exact ⟨fun h => h.elim (fun e => e.symm ▸ hx) (fun a => a.elim (fun e => e.symm ▸ hy) id),
      fun h => .inr (.inr h)⟩
  obtain ⟨f,g⟩ := ready v l
  obtain ⟨w,d,m⟩ := Projection.project _ v.1 v.2.1 f g
  have tu : names w.1 = l := m.left.trans (Near.ordered_names v.1.1 h.mem eq h.up)
  have td : names w.2 = j := m.right.trans (Near.ordered_names (v.1.2.nodup v.1.1)
    (fun _ mi => v.1.2.mem_iff.mp (h.mem (pm.mem_iff.mpr mi)))
    (fun i => (eq i).trans pm.mem_iff) h.dn)
  have negs (i : Nat) (mi : i ∈ l) : Neg w i ↔ Neg s i := by
    rw [←blank_sign w,m.blank_restrict.symm,blank_sign]
    exact cut_neg v ((mem_cut ..).mpr ⟨h.mem mi,by simp [kept,mi]⟩)
  have ok (i : Nat) (mi : i ∈ a::(upper ps ++ o.toList)) : Positive w i := by
    have ml : i ∈ l := by
      simp only [l,top,List.mem_cons,List.mem_append] at mi ⊢; grind
    exact Bool.eq_false_iff.mpr fun bad => Bool.eq_false_iff.mp (h.posi _ mi) ((negs _ ml).mp bad)
  have startEq := read_start m.valid tu td ((negs x List.mem_cons_self).mpr h.nx)
    ((negs y (pm.mem_iff.mpr List.mem_cons_self)).mpr h.ny)
    ((negs t (by simp [l,top])).mpr h.nt) ok
  have valid := m.valid
  cases ps with
  | nil =>
    cases o with
    | none => exact False.elim (h.longEnough.elim (· rfl) (· rfl))
    | some b =>
      have small : ∃ z, VisibleP z ∧ Cost (6*w.1.length) w z ∧ Cost (6*w.1.length) z w := by
        rw [startEq] at valid ⊢
        exact Two.solution _ _ _ _ _ valid
      exact lifted (Nat.le_trans (by decide) (Nat.le_add_left _ _)) v ⟨_,_,f,g,m⟩ small
  | cons p ps =>
    obtain ⟨u,c⟩ := p
    apply lifted (Nat.le_add_right K _) v ⟨_,_,f,g,m⟩
    rw [startEq] at valid ⊢
    exact solution _ _ _ _ _ _ _ _ valid

theorem FrameOrder.trip (h : FrameOrder s r x a t y o ps) (solution : Solution K) (v : Proper s) :
    ∃ z, Proper z ∧ four z ∧ Cost (pathCost K*s.1.length) s z ∧
      Cost (pathCost K*s.1.length) z s := by
  cases r
  · obtain ⟨z,vz,p,c,d⟩ := direct h solution v
    exact ⟨z,vz,p.four vz.1 vz.2.1,c,d⟩
  have rev : FrameOrder s.swap false x a t y o ps :=
    ⟨h.first,h.second,h.mem.trans v.1.2.subset,h.up,h.dn,
      by rw [Select.Neg,Near.swap_sign]; exact h.nx,by rw [Select.Neg,Near.swap_sign]; exact h.ny,
      by rw [Select.Neg,Near.swap_sign]; exact h.nt,
      fun i m => by rw [Positive,Near.swap_sign]; exact h.posi i m,h.longEnough⟩
  obtain ⟨z,vz,p,c,d⟩ := direct rev solution (Near.flip v)
  have len : s.swap.1.length = s.1.length := by simpa [names] using v.1.2.length_eq.symm
  rw [len] at c d
  have ok := Near.flip vz
  exact ⟨_,ok,(Near.swap_visible vz p).four ok.1 ok.2.1,Shuffle.swap_cost c,Shuffle.swap_cost d⟩

end Qwe.Rauzy.Return.Induced
