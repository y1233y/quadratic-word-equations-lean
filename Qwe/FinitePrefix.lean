import Qwe.FiniteRows

/-! Prefix test on signed integers and its interpretation for the
two-row pair. A successful check rules out all proper prefix sets. -/
namespace Qwe.Rauzy.Finite
variable {p : Local.Row} {n : Nat}

theorem valid (hp : (p.map Int.natAbs).Perm (Local.indices n)) : Valid (state p) := by
  have len : p.length = n := by simpa [Local.indices] using hp.length_eq
  unfold Valid state pair
  rw [row_names,row_names,indices_top,len]
  exact ⟨List.Pairwise.map _ (fun a b diff h => diff (Nat.succ.inj h)) List.nodup_range,hp.symm⟩

theorem irred (h : Local.irreducible p = true) : Irred (state p) := by
  intro k pos le eq
  rw [size] at le
  have inside : k ∈ Local.indices (p.length-1) := by
    exact List.mem_map.mpr ⟨k-1,List.mem_range.mpr (by omega),by omega⟩
  obtain ⟨x,hx,gt⟩ := List.any_eq_true.mp (List.all_eq_true.mp h k inside)
  have strict : k < x.natAbs := of_decide_eq_true gt
  simp only [state,pair,row_names,indices_top,←List.map_take,Local.indices,List.take_range,
    Nat.min_eq_left (Nat.le_of_lt le)] at eq
  obtain ⟨j,hj,eq⟩ := List.mem_map.mp (eq.mem_iff.mpr (List.mem_map_of_mem hx))
  have := List.mem_range.mp hj
  omega

theorem p_pattern : Equivalent Marked.P (state Local.pattern) := by
  let f (i : Nat) := if i < 4 then i+1 else if i = 4 then 0 else i
  refine ⟨f,fun _ => false,?_,?_,rfl⟩
  · intro i j h
    unfold f at h
    split at h <;> split at h <;> (try split at h) <;> (try split at h) <;> omega
  · intro i
    refine ⟨if i = 0 then 4 else if i ≤ 4 then i-1 else i,?_⟩
    unfold f
    split <;> (try split) <;> (try split) <;> (try split) <;> omega

end Qwe.Rauzy.Finite

namespace Qwe.Rauzy
variable {s t : State} {f : Nat → Nat} {d : Nat → Bool}

theorem blank_valid (s : State) : Valid (blank s) ↔ Valid s := by
  simp [Valid,blank,names,List.map_map,blankCell,Function.comp_def]

theorem blank_irred (s : State) : Irred (blank s) ↔ Irred s := by
  simp [Irred,blank,names,List.map_map,blankCell,Function.comp_def]

theorem blank_distinct (s : State) : Distinct (blank s) ↔ Distinct s := by
  simp [Distinct,Negative.Distinct,forget,strip,names,blank,List.map_map,blankCell,Function.comp_def]

theorem Bare.valid (h : Bare s t) (v : Valid s) : Valid t :=
  (blank_valid _).mp (Equivalent.valid h ((blank_valid _).mpr v))

theorem Bare.irred (h : Bare s t) (i : Irred s) : Irred t :=
  (blank_irred _).mp (Equivalent.irred h ((blank_irred _).mpr i))

theorem Bare.distinct (h : Bare s t) (a : Distinct s) : Distinct t :=
  (blank_distinct _).mp (Equivalent.distinct h ((blank_distinct _).mpr a))

theorem Equivalent.bare (h : Equivalent s t) : Bare s t := by
  obtain ⟨f,d,hf,sf,rfl⟩ := h
  exact ⟨f,d,hf,sf,by simp [blank,rename,List.map_map,blankCell,paint,Function.comp_def]⟩

end Qwe.Rauzy
