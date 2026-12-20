import Qwe.SelectGlobal
import Qwe.SelectExtra
import Qwe.EntryBridge

/-! §10.1–2. Existence of a projection for Finite Check 29. No
hypothesis on the number of cycles or on the gap labels is needed. -/
namespace Qwe.Rauzy.Select
variable {s : State}

theorem witness (v : Proper s) (neg : BothNegative s) (notFound : ¬ Finite.Filtered s) :
    conditionA s := by
  have safe (l : List Nat) (le : l.length ≤ 4) (ir : Irred (cut s l)) :
      conditionA (cut s l) ∧ ¬ Finite.Extra (cut s l) := by
    obtain ⟨a,b⟩ := ready v l
    have size := cut_le v l
    have no : ¬ (¬ conditionA (cut s l) ∨ Finite.Extra (cut s l)) :=
      fun test => notFound ⟨keep s l,a,b,ir,by change (cut s l).1.length ≤ 6; omega,test⟩
    exact ⟨Classical.byContradiction fun h => no (.inl h),fun h => no (.inr h)⟩
  apply assemble v neg
  · intro l h
    have le : l.length ≤ 4 := by cases h <;> simp
    have ir := special_irred v h
    exact (safe l le ir).2 (special_extra v neg h ir)
  · intro l sub le
    exact read_values v (fun i m => (sub i m).1) (safe l le (inner_connected v sub)).1

theorem find (v : Proper s) (neg : BothNegative s) (fail : ¬conditionA s) : Finite.Filtered s :=
  Classical.byContradiction fun h => fail (witness v neg h)

theorem four (v : Proper s) (neg : BothNegative s) (fail : ¬conditionA s) : Finite.Found s 14 :=
  Finite.to_four v neg ((Finite.filtered_iff v.1 v.2.1).mp (find v neg fail))

end Qwe.Rauzy.Select

namespace Qwe.Rauzy.Marked

theorem selection : Selection :=
  fun _ _ reg neg fail => Select.find reg.1 neg fail

/-- First assertion of the entry proposition. The endpoint is an
actual full state reached by a directed path, without any relabelling. -/
theorem entry_four {s : State} (v : Proper s) (neg : BothNegative s) (fail : ¬conditionA s) :
    ∃ as t, Path s as t ∧ runs as ≤ 14 ∧ as.length ≤ 14 * s.1.length ∧
      Proper t ∧ VisibleP t ∧ four t := Select.four v neg fail

theorem entry_of_promotion {a b K : Nat} (le : a ≤ b) (promotion : Promotion K) :
    (geometry a b le).Entry (14 + K) :=
  entry_from_finite le selection promotion

theorem main_from_promotion {a b D : Nat} {le : a ≤ b} (dm : DayManea D)
    (promote : ∃ K, Promotion K) (connect : ∃ K, (geometry a b le).SameParity K)
    (reps : ∃ K, (geometry a b le).Representatives K)
    (first : (geometry a b le).ExcludeEntry) :
    (∃ C, Proposition11 C) ∧ (∃ L, CertificateBound L 15) :=
  main_from_finite dm selection promote connect reps first

end Qwe.Rauzy.Marked
