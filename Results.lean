import Qwe.PaperClosed

/-! Entry points for the accompanying manuscript. The diameter premise
of the paper's proofs is supplied by the proof for permutations included
in this project. The lower bound in Corollary 3 is an explicit input. -/

namespace Manuscript
open Qwe

theorem theorem1 :
    ∃ C, ∀ (A : List Nat) (s : System), (∀ e ∈ s, AlphabetOn A e) → sysQuad s →
      (∃ h, sysSolves h s ∧ ∀ x c, c ∈ h x → c ∈ A) →
        ∃ h, sysSolves h s ∧ (∀ x c, c ∈ h x → c ∈ A) ∧
          common h s ≤ 2 ^ (C * sysSize s ^ 13) :=
  Paper.theorem1 Rauzy.Paper.independent

theorem theorem2 :
    (∃ C, AcceptBound C 15) ∧ (∃ E, DiameterBound E 16) :=
  Paper.theorem2 Rauzy.Paper.independent

open Bit

theorem membership : Model.InNP Language := Paper.verified.1

theorem completeness (hard : Model.NPHard Ordered.Source) :
    Model.NPComplete Language := Paper.verified.2 hard

#print axioms theorem1
#print axioms theorem2
#print axioms membership
#print axioms completeness
end Manuscript
