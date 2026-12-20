import Qwe.FiniteNormalize
import Qwe.FinitePrefix
import Qwe.FilterProject

/-! Transport the retained four letters through the signed renaming,
then reinsert arbitrary hidden variables and gap words. -/
namespace Qwe.Rauzy

variable {s t : State} {k : Nat → Bool}

private theorem ready_blank (u : Row) :
    Plus.Ready k (u.map blankCell) ↔ Plus.Ready k u := by
  cases u <;> simp [Plus.Ready,blankCell]

private theorem visible_blank (s : State) : VisibleP (blank s) ↔ VisibleP s := by
  simp only [VisibleP,Bare,blank_restrictTo]
  have eq : blank (blank s) = blank s := by
    simp [blank,blankCell,List.map_map,Function.comp_def]
  rw [eq]
  exact exists_congr fun _ =>
    and_congr (ready_blank _) (and_congr (ready_blank _) Iff.rfl)

private theorem visible_rename (h : VisibleP s) (e : Equivalent s t) : VisibleP t := by
  obtain ⟨k,top,bot,p⟩ := h
  obtain ⟨f,d,hf,sf,rfl⟩ := e
  let g i := Classical.choose (sf i)
  let r := k ∘ g
  have left (i : Nat) : g (f i) = i := hf _ _ (Classical.choose_spec (sf (f i)))
  have adapt (u : Row) (a : Plus.Ready k u) : Plus.Ready r (u.map (paint f d)) := by
    obtain ⟨x,w,rfl,h⟩ := a
    exact ⟨_,_,rfl,by simp [r,paint,left,h]⟩
  have row (u : Row) :
      (u.map (paint f d)).filter (fun x => r x.name) =
        (u.filter (fun x => k x.name)).map (paint f d) := by
    rw [List.filter_map]
    exact congrArg (List.map _) (List.filter_congr fun x _ => congrArg k (left x.name))
  have eq : Equivalent (restrictTo k s) (restrictTo r (rename f d s)) :=
    ⟨f,d,hf,sf,Prod.ext (row s.1).symm (row s.2).symm⟩
  exact ⟨r,adapt _ top,adapt _ bot,Equivalent.trans p eq.bare⟩

theorem VisibleP.bare (h : VisibleP s) (e : Bare s t) : VisibleP t :=
  (visible_blank t).mp (visible_rename ((visible_blank s).mpr h) e)

namespace Finite
variable {p : Local.Row} {l : List Nat}

private theorem erase_row (l : List Nat) (p : Local.Row)
    (eq : l = (Local.indices p.length).filter l.contains) :
    restrictTo l.contains (state p) =
      pair (l.map Int.ofNat) (p.filter fun x => l.contains x.natAbs) := by
  apply Prod.ext
  · change ((Local.top p.length).map cell).filter _ = (l.map Int.ofNat).map cell
    rw [List.filter_map,Local.top,List.filter_map]
    apply congrArg (List.map cell)
    apply congrArg (List.map Int.ofNat)
    exact eq.symm
  · exact List.filter_map

private theorem kept_valid (v : Valid (state p)) (k : Nat → Bool) :
    Valid (restrictTo k (state p)) := by
  have eq (u : Row) : names (u.filter (fun x => k x.name)) = (names u).filter k :=
    List.filter_map.symm
  simp only [Valid,restrictTo,eq]
  exact ⟨List.Pairwise.filter k v.1,v.2.filter k⟩

theorem visible (v : Valid (state p)) (pos : 0 < p.length)
    (h : Local.project p l = some Local.pattern) : VisibleP (state p) := by
  unfold Local.project at h
  split at h
  case isFalse => contradiction
  rename_i ok
  simp only [Bool.and_eq_true,beq_iff_eq] at ok
  obtain ⟨⟨eq,head⟩,last⟩ := ok
  have nz : ∀ x ∈ l.map Int.ofNat, x ≠ 0 := by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hx
    have mem := (List.mem_filter.mp (eq ▸ hi : i ∈ (Local.indices p.length).filter l.contains)).1
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp mem
    simp; omega
  have pv := kept_valid v l.contains
  rw [erase_row _ _ eq] at pv
  have e := norm pv nz
  rw [Option.some.inj h,←erase_row _ _ eq] at e
  refine ⟨l.contains,?_,?_,(p_pattern.trans e.symm).bare⟩
  · cases p with
    | nil => contradiction
    | cons x xs =>
      simp only [state,pair,Local.top,Local.indices,List.length_cons,List.range_succ_eq_map,
        List.map_cons]
      exact ⟨_,_,rfl,head⟩
  · cases p with
    | nil => contradiction
    | cons x xs => exact ⟨_,_,rfl,last⟩

end Finite
end Qwe.Rauzy
