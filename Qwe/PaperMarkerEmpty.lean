import Qwe.PaperMarkerPorts

/-! §14.1. Clear the negative lists at the two endpoints in order
B, C. The positive subproblem keeps all other names, including any
newly parallel pairs, and its marker identities are unchanged. -/
namespace Qwe.Rauzy.Near.Five
open Marked Markers Chains.Distribution
variable {s : State} {X Y : Lists} {L : List Nat}

private theorem next (more : X 2 ≠ [] ∨ X 3 ≠ []) :
    ∃ k, (k = 2 ∨ k = 3) ∧ (X 2 ≠ [] → k = 2) ∧ ∃ p w, X k = p :: w := by
  by_cases b : X 2 ≠ []
  · exact ⟨2,.inl rfl,fun _ => rfl,List.exists_cons_of_ne_nil b⟩
  exact ⟨3,.inr rfl,fun h => False.elim (b h),List.exists_cons_of_ne_nil (more.resolve_left b)⟩

theorem clear_negative {X : Lists} (frm : MarkerFrame s) (v : Proper s) (M : Kit) (fit : Fits s L X) :
    ∃ Y, Fits s L Y ∧ Y 2 = [] ∧ Y 3 = [] ∧
      Cost (33*(L.length-(X 0).length)) (Cuts.expand M s X) (Cuts.expand M s Y) ∧
      Cost (33*(L.length-(X 0).length)) (Cuts.expand M s Y) (Cuts.expand M s X) := by
  by_cases more : X 2 ≠ [] ∨ X 3 ≠ []
  case neg =>
    have e := (Equivalent.refl (Cuts.expand M s X)).cost.mono
      (Nat.zero_le (33*(L.length-(X 0).length)))
    exact ⟨X,fit,Classical.byContradiction fun h => more (.inl h),
      Classical.byContradiction fun h => more (.inr h),e,e⟩
  obtain ⟨k,hk,_,p,w,l⟩ := next more
  have mk := support fit.1.1 (show p ∈ X k by simp [l])
  obtain ⟨x,h,q,b⟩ := frm.topHead
  have a : 0 ∈ names s.1 := List.mem_map.mpr ⟨x,by rw [q]; simp,congrArg Cell.name b⟩
  let base := setL X k w
  let Y := push base 0 p
  have old : push base k p = X := by simp only [push,base,setL_same,setL_over,←l,setL_old]
  have h : Clean (names s.1) (push base k p) := old.symm ▸ fit.1
  have nat := (pop_ids (B := base) v.1.1 a (at_end false p _)).trans
    (pop_ids (B := base) v.1.1 mk (at_end false p _)).symm
  change (ids (names s.1) Y).Perm (ids (names s.1) (push base k p)) at nat
  rw [old] at nat
  have fit' : Fits s L Y :=
    ⟨⟨(fit.1.1.set mk).set a,nat.symm.nodup fit.1.2⟩,nat.trans fit.2⟩
  obtain ⟨f,g⟩ := lift_exchange frm v M hk h fit'.1
  rw [old] at f g
  have add : (Y 0).length = (X 0).length+1 := by
    simp [Y,push,base,show 0 ≠ k by omega]
  have size : mass (names s.1) Y = L.length := by simpa [mass,ids] using fit'.2.length_eq
  have room := row_bound (A := Y) a
  have decrease : L.length - (Y 0).length < L.length - (X 0).length := by omega
  obtain ⟨Z,ok,t,u,before,after⟩ := clear_negative frm v M fit'
  exact ⟨Z,ok,t,u,(f.trans before).mono (by omega),(after.trans g).mono (by omega)⟩
termination_by L.length-(X 0).length
decreasing_by exact decrease

private theorem omit_empty (X : Lists) (b : X 2 = []) (c : X 3 = []) (l : List Nat) :
    (l.filter keep).flatMap X = l.flatMap X := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    by_cases ok : keep i = true
    · simp [ok,ih]
    have z : X i = [] := by
      simp [keep] at ok
      by_cases h : i = 2
      · rwa [h]
      rw [ok h,c]
    simp [ok,ih,z]

private theorem restrict (fit : Fits s L X) (b : X 2 = []) (c : X 3 = []) :
    Clean (live s) X ∧ (ids (live s) X).Perm L := by
  have eq : ids (live s) X = ids (names s.1) X := by rw [ids,ids,live,omit_empty X b c]
  refine ⟨⟨?_,eq.symm ▸ fit.1.2⟩,eq.symm ▸ fit.2⟩
  intro i off
  by_cases ok : i ∈ names s.1
  · by_cases h : i = 2
    · rwa [h]
    by_cases g : i = 3
    · rwa [g]
    exact False.elim (off (List.mem_filter.mpr ⟨ok,by simp [keep,h,g]⟩))
  exact fit.1.1 _ ok

theorem adjust_lists (frm : MarkerFrame s) (M : Kit) (v : Proper s)
    (x : Fits s L X) (y : Fits s L Y) :
    Cost (234 * L.length) (Cuts.expand M s X) (Cuts.expand M s Y) := by
  obtain ⟨U,u,b,c,forward,_⟩ := clear_negative frm v M x
  obtain ⟨V,w,b',c',_,back⟩ := clear_negative frm v M y
  obtain ⟨cu,pu⟩ := restrict u b c
  obtain ⟨cv,pv⟩ := restrict w b' c'
  have plan := PaperLists.oriented (hub frm v) (List.Pairwise.filter _ v.1.1)
    cu cv (pu.trans pv.symm)
  have mid := apply_plan frm v M u.1 plan
  have size : mass (live s) U = L.length := by simpa [mass,ids] using pu.length_eq
  exact ((forward.trans mid).trans back).mono (by omega)

end Qwe.Rauzy.Near.Five
