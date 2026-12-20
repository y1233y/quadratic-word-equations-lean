import Qwe.ReturnComplete

/-! Lemma 21 with both terminal heads included explicitly. -/
namespace Qwe.Rauzy
namespace Marked
theorem lemma21_path {a b : Nat} (le : a ≤ b) (ha : Return.threshold ≤ a)
    {root s t : State} {as : List Act} (hi : 6 ≤ mu root)
    (p : Along ((geometry a b le).Exterior root) s as t) :
    Negative.NoReturn (as.map Prod.snd) ∧
    (∀ x ∈ Negative.rLosers (as.map Prod.snd), ¬Active t x ∧ ∀ d, x ≠ Return.head t d) ∧
    Negative.rCount (as.map Prod.snd) ≤ s.1.length ∧
    Negative.negWins (as.map Prod.snd) ≤ 3 * s.1.length := by
  have no := Return.absent le ha hi
  have nr := noReturn_of_noEncounter p (fun _ ex => ex.1.1) no
  have v := p.start.1.1.1
  refine ⟨nr,Return.final_heads p (fun _ ex => ex.1.1) no,?_⟩
  simpa [forget,strip,names] using Negative.noReturn_bound (p.path.forget v) v nr
end Marked
end Qwe.Rauzy
