import Qwe.PaperPotentialBounds
import Qwe.PaperPaths
import Qwe.PaperEntry
import Qwe.PaperPositive
import Qwe.PaperNP
import Qwe.PaperPool
import Qwe.PaperReturn
import Qwe.EndpointBound
import Qwe.DualFinite

/-!
Main bounds in the order of §§3–7. The positive diameter estimate is
a parameter of this proof. The short independent proof of that estimate
for permutations is used only in PaperClosed. The entry and parity
inputs are isolated so that individual finite verifications can also
be audited separately.
-/
namespace Qwe.Paper
open Rauzy Marked Rauzy.Paper
variable {D : Nat}

/-- Include the cost of inverse transport on the contracted diagram. -/
def paperOuter := innerRadius + 1 + paperPrepCost innerRadius
theorem paperOrder : innerRadius ≤ paperOuter := by unfold paperOuter; omega
theorem inner_large : Near.fiveCost + 12 ≤ innerRadius := by
  unfold innerRadius Return.threshold Return.radius Near.radius
  omega

theorem assemble (diam : Diameter811 D)
    (enter : ∃ K, (geometry innerRadius paperOuter paperOrder).Entry K)
    (same : ∃ K, (geometry innerRadius paperOuter paperOrder).SameParity K) :
    ∃ C, Proposition11 C := by
  -- Keep the subsequent shortening and run count in §§3 and 5 separate.
  have claims : Marked.Claims paperOrder :=
    ⟨enter, same, ⟨_,paper_lemma20 paperOrder inner_large (Nat.le_refl _)⟩,
     paper_exclude_entry paperOrder (Nat.le_refl _)⟩
  exact proposition11_of_geometry (from_diameter diam)
    ((geometry innerRadius paperOuter paperOrder).discharge claims.obligations)

theorem proposition11 (diam : Diameter811 D) : ∃ C, Proposition11 C :=
  assemble diam ⟨_,paper_entry paperOrder⟩ ⟨_,same_parity paperOrder⟩

theorem system_bound (diam : Diameter811 D) : ∃ C, SystemBound C 13 := by
  obtain ⟨_,short⟩ := proposition11 diam
  have b := Signed.paper_balanced short
  exact ⟨_,systems_of_balanced (by decide) boundary_reduction b⟩

theorem theorem1 (diam : Diameter811 D) :
    ∃ C, ∀ (A : List Nat) (s : System), (∀ e ∈ s, AlphabetOn A e) → sysQuad s →
      (∃ h, sysSolves h s ∧ ∀ x c, c ∈ h x → c ∈ A) →
        ∃ h, sysSolves h s ∧ (∀ x c, c ∈ h x → c ∈ A) ∧
          common h s ≤ 2 ^ (C * sysSize s ^ 13) := by
  obtain ⟨C,b⟩ := system_bound diam
  refine ⟨C,?_⟩
  rintro A s alph quad ⟨f,sol,_⟩
  obtain ⟨h,a,l⟩ := b _ quad ⟨f,sol⟩
  obtain ⟨q,k⟩ := common_restrict A s h alph a
  exact ⟨_,q,fun _ _ hit => of_decide_eq_true (List.mem_filter.mp hit).2,Nat.le_trans k l⟩

theorem accepting_path_bound (diam : Diameter811 D) : ∃ C, AcceptBound C 15 := by
  obtain ⟨_,b⟩ := system_bound diam
  exact ⟨_,accepting b⟩

theorem theorem2 (diam : Diameter811 D) :
    (∃ C, AcceptBound C 15) ∧ (∃ E, DiameterBound E 16) := by
  obtain ⟨_,b⟩ := system_bound diam
  exact ⟨accepting_path_bound diam,⟨_,main_diameter_reduction (lemma8 b)⟩⟩

open Bit

/-- Certificate length and checking cost, followed by the total reduction
from the regular-ordered language in the very same encoding. The last
conjunct gives the cost of composing with any supplied source reduction.
It does not assert the external NP-hardness theorem. -/
def CertificateBounds : Prop :=
  (∃ C, ∀ s, Language s ↔ ∃ p : Stream, p.length ≤ C*s.length^15 ∧
    (machine s p).1 = true) ∧
  (∀ s p, (machine s p).2 ≤ 14*(s.length+p.length+8)^3) ∧
  (∀ s, Ordered.Source s ↔ Language (Ordered.transduce s).1) ∧
  (∀ s, (Ordered.transduce s).2 ≤ 24*(s.length+8)^3 ∧
     (Ordered.transduce s).1.length ≤ s.length + 16) ∧
  (∀ (A : Stream → Prop) (f : Stream → Stream × Nat) (C k : Nat),
    (∀ s, A s ↔ Ordered.Source (f s).1) →
    (∀ s, (f s).1.length ≤ C*(s.length+8)^k ∧ (f s).2 ≤ C*(s.length+8)^k) →
    ∀ s, (A s ↔ Language (Ordered.transduce (f s).1).1) ∧
      (Ordered.transduce (f s).1).1.length ≤ (C+16)*(s.length+8)^k ∧
      (f s).2 + (Ordered.transduce (f s).1).2 ≤
        (C + 24*(C+8)^3)*(s.length+8)^(k*3))

theorem certificate_bounds (diam : Diameter811 D) : CertificateBounds := by
  obtain ⟨_,short⟩ := accepting_path_bound diam
  obtain ⟨time,spec⟩ := verification (certificates_of_accept short)
  exact ⟨⟨_,spec⟩,time,Ordered.correct,Ordered.resources,
    fun _ f _ _ src bound => Ordered.compose f src bound⟩

/-- Corollary 3 on bit strings. The second conjunct assumes hardness of
the encoded regular-ordered language in this model. StatementAudit.lean
also gives the reduction from the version with both sides nonempty. -/
def Corollary3 : Prop :=
  Model.InNP Language ∧ (Model.NPHard Ordered.Source → Model.NPComplete Language)

theorem corollary3 (diam : Diameter811 D) : Corollary3 := by
  obtain ⟨⟨_,spec⟩,time,_⟩ := certificate_bounds diam
  have verifier := Model.machine_program Model.parse_program Model.cert_program Model.execute_program
  have reduction := Model.reduction_program Model.parse_program Model.inspectOrdered_program
  have upper := Model.membership verifier time spec
  exact ⟨upper,fun cited => ⟨upper,Model.hardness reduction cited⟩⟩

end Qwe.Paper
