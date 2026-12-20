import Qwe.FiniteInput
import Qwe.SelectExtraMap
namespace Qwe.Rauzy.Near
open Marked Finite Select

variable {s t : State} {u w l : List Nat} {p : Local.Row} {i : Nat}

def code (s : State) (u w : List Nat) : Local.Row :=
  w.map fun i => if Negative.negative (forget s) i then -Int.ofNat (u.idxOf i+1)
                 else Int.ofNat (u.idxOf i+1)

theorem ordered_names {k : Nat → Bool} (nd : l.Nodup) (sub : u ⊆ l)
    (eq : ∀ i, k i = true ↔ i ∈ u)
    (sorted : u.Pairwise (fun i j => l.idxOf i < l.idxOf j)) : l.filter k = u := by
  have n : u.Nodup := sorted.imp (by intro x y lt e; subst x; omega)
  have a : l.Pairwise (fun i j => l.idxOf i < l.idxOf j) := by
    rw [List.pairwise_iff_getElem]
    intro i j hi hj ij
    rw [nd.idxOf_getElem _ hi,nd.idxOf_getElem _ hj]
    exact ij
  apply List.Perm.eq_of_pairwise (fun i j _ _ lt gt => False.elim (Nat.not_lt_of_ge
    (Nat.le_of_lt gt) lt)) (a.filter k) sorted
  apply (List.perm_ext_iff_of_nodup (nd.filter k) n).mpr
  intro i
  rw [List.mem_filter,eq]
  exact ⟨And.right,fun a => ⟨sub a,a⟩⟩

theorem represented (v : Valid t) (top : names t.1 = u) (bot : names t.2 = w)
    (neg : ∀ i ∈ u, Neg t i ↔ Neg s i) : Bare (state (code s u w)) t := by
  obtain ⟨p,h⟩ := represent v
  obtain ⟨f,num⟩ := Numbering.of_bare v h
  have vp := h.valid v
  have upper := num.top
  have lower := num.bot
  simp only [state,pair,row_names,indices_top,top,bot] at upper lower
  have val {i} (m : i ∈ u) : f i = u.idxOf i + 1 := by
    have pos := List.idxOf_lt_length_of_mem m
    have len : u.length = p.length := by simpa [Local.indices] using (congrArg List.length upper).symm
    have cmp := congrArg (fun l : List Nat => l[u.idxOf i]?) upper
    have a : u.idxOf i < (Local.indices p.length).length := by simpa [Local.indices,←len]
    have b : u.idxOf i < (u.map f).length := by simpa
    change (Local.indices p.length)[u.idxOf i]? = (u.map f)[u.idxOf i]? at cmp
    rw [List.getElem?_eq_getElem a,List.getElem?_eq_getElem b] at cmp
    simp only [Local.indices,
      List.getElem_map,List.getElem_range,List.getElem_idxOf,Option.some.injEq] at cmp
    exact cmp.symm
  have pm : u.Perm w := top ▸ bot ▸ v.2
  have eq : p = code s u w := by
    apply List.ext_getElem (by simpa [code] using congrArg List.length lower)
    intro j hj hw
    have jw : j < w.length := by simpa [code] using hw
    have mem : w[j] ∈ u := pm.mem_iff.mpr (List.getElem_mem jw)
    have atj : p[j].natAbs = f w[j] := by
      have e := congrArg (fun l : List Nat => l[j]?) lower
      simpa [List.getElem?_eq_getElem hj,List.getElem?_eq_getElem jw] using e
    have sn := (num.neg (w[j]) (by rwa [Mem,top])).trans (neg _ mem)
    have hi : signAt (state p).2 p[j].natAbs = decide (p[j] < 0) :=
      signAt_mem (vp.2.nodup vp.1) (List.mem_map_of_mem (List.getElem_mem hj))
    have lo (l : List Nat) : signAt ((l.map Int.ofNat).map cell) p[j].natAbs = false := by
      induction l with
      | nil => rfl
      | cons i l ih =>
        rw [List.map_cons,List.map_cons,signAt_cons,ih]
        simp [cell,show ¬ (i : Int) < 0 by omega]
    rw [←atj] at sn
    change ((signAt (state p).1 p[j].natAbs != signAt (state p).2 p[j].natAbs) = true ↔
      Negative.negative (forget s) w[j] = true) at sn
    rw [hi,show signAt (state p).1 p[j].natAbs = false from lo _] at sn
    simp at sn
    simp only [code,List.getElem_map]
    rw [←val mem,←atj]
    split
    · rename_i a; exact by simpa using (congrArg (fun z : Int => -z) (Int.ofNat_natAbs_of_nonpos (Int.le_of_lt (sn.mpr a)))).symm
    · rename_i a; exact (Int.natAbs_of_nonneg (Int.le_of_not_gt (fun lt => a (sn.mp lt)))).symm
  rw [←eq]
  exact Equivalent.symm h

end Qwe.Rauzy.Near
