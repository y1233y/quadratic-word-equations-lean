import Qwe.CutBound
import Qwe.RootTag

/-! Lemma 17(1). Restoring the original gap words does not change the
run count. Fresh labels are used only inside the proof. -/
namespace Qwe.Rauzy.Marked
open Diagram

variable {s t : State} {as : List Act}

/-- All n, including arbitrarily many parallel pairs and repeated or
empty gap words. Equivalence at the endpoint is exactly that of Cost. -/
theorem small_rank (v : Valid s) (d : Distinct s) (i : Irred t)
    (p : Path s as t) (small : mu s ≤ 5) :
    Cost (Cuts.bound * s.1.length^2) s t := by
  obtain ⟨r,_,m,dis⟩ := frame_ok v d
  obtain ⟨G,h,reg,count⟩ := tag_frame dis r
  have cap : nonparallel G m (tagged s).1 ≤ 10 := by
    rw [count]
    exact nonparallel_small dis v d small false
  have idx := Indexed.of_labelled h ⟨s,v,rfl⟩
  have vt : Valid (tagged s) := by simpa [Valid,tagged] using v
  have dt : Distinct (tagged s) := by
    apply (distinct_fill (contents s) _).mp
    rwa [fill_tagged v]
  have pe : Path (fill (contents s) (tagged s)) as t := by rwa [fill_tagged v]
  obtain ⟨w,q,rfl⟩ := unfill_path (contents s) pe
  have c := Cuts.bounded h reg idx vt dt q ((irred_fill _ _).mp i) cap
  have result := c.fill (contents s)
  rw [fill_tagged v,show (tagged s).1.length = s.1.length by simp [tagged]] at result
  exact result

/-- The precise obligation used by the earlier conditional reduction. -/
def Contraction (K : Nat) : Prop :=
  ∀ {s t : State} {as : List Act}, Valid s → Distinct s → Irred t → Path s as t →
    Labelled s → mu s ≤ 5 → 10 < s.1.length →
    (∃ x ∈ (frame s).points, T (frame s) x = B (frame s) x) →
    Cost (K * s.1.length ^ 2) s t

theorem contraction : Contraction Cuts.bound :=
  fun v d i p _ small _ _ => small_rank v d i p small

theorem lemma17_one {a b : Nat} (le : a ≤ b) : (geometry a b le).Small Cuts.bound :=
  fun v d i p _ small => small_rank v d i p small

end Qwe.Rauzy.Marked
