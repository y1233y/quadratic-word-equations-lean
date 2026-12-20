import Qwe.PaperAlternating
import Qwe.FiveBack

/-! Arbitrary witnesses for Definition 31. The row containing the
five-name projection need not be irreducible. Check the one-cycle
condition on the five retained names only. -/
namespace Qwe.Rauzy.Near
open Marked Promote Finite Select
variable {p w : Local.Row} {s t : State} {a b : Nat}

theorem valid_of_local (h : Local.valid p = true) : Valid (state p) := by
  have sub : Local.indices p.length ⊆ p.map Int.natAbs := by
    intro i hi
    simpa using List.all_eq_true.mp ((Bool.and_eq_true _ _).mp h).2 i hi
  have nd : (Local.indices p.length).Nodup :=
    List.Pairwise.map _ (fun _ _ ne e => ne (Nat.succ.inj e)) List.nodup_range
  exact Finite.valid (perm_subset nd sub (by simp [Local.indices])).symm

/-- Directly follow the alternating walk on the ten points of every
five-name witness accepted by the test in Appendix A.4. -/
def fiveInputs :=
  ((Entry.orders 5).flatMap Check.signs).filter fun q =>
    Check.hasBase (state q) && Local.irreducible q && Local.typeFive q

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
theorem fiveTable : fiveInputs.length = 13 ∧
    fiveInputs.all (fun q => CycleWalk.test (state q)) = true := by decide +kernel

theorem fivePattern_of_cycle {l : List Nat} (ok : Local.five p l = true)
    (cycle : Proper (state p) → Marked.cycles (state p) = 1) :
    Proper (state p) ∧ ((state p).1.length = 5 ∧ Base (state p) ∧ cycles (state p) = 1) := by
  simp only [Local.five,Bool.and_eq_true,beq_iff_eq] at ok
  obtain ⟨⟨⟨valid,ir⟩,type⟩,proj⟩ := ok
  have n : p.length = 5 := beq_iff_eq.mp ((Bool.and_eq_true _ _).mp type).1
  have v : Proper (state p) := ⟨valid_of_local valid,distinct valid,irred ir⟩
  have base := base_of_visible v (visible v.1 (by omega) proj)
  exact ⟨v,(Finite.size p).trans n,base,cycle v⟩

theorem fivePattern {l : List Nat} (ok : Local.five p l = true) :
    Proper (state p) ∧ ((state p).1.length = 5 ∧ Base (state p) ∧ cycles (state p) = 1) := by
  apply fivePattern_of_cycle ok
  intro v
  simp only [Local.five,Bool.and_eq_true,beq_iff_eq] at ok
  obtain ⟨⟨⟨_,ir⟩,type⟩,proj⟩ := ok
  have n : p.length = 5 := beq_iff_eq.mp ((Bool.and_eq_true _ _).mp type).1
  have base := base_of_visible v (visible v.1 (by omega) proj)
  have perm := v.1.2.symm
  simp only [state,pair,row_names,indices_top,n] at perm
  have mem : p ∈ fiveInputs := List.mem_filter.mpr ⟨List.mem_flatMap.mpr
    ⟨_,Entry.included_order perm,Check.signs_cover p⟩,by rw [Check.hasBase_yes base,ir,type]; rfl⟩
  exact CycleWalk.test_one v (List.all_eq_true.mp fiveTable.2 p mem)

end Qwe.Rauzy.Near
