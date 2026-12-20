import Qwe.PaperSevenForest
import Qwe.PaperFiveLift
import Qwe.PaperSevenParity
import Qwe.PaperEntryCheck

/-! The fixed-point graph of §9.1. Every vertex covered below has a
route to **any** one of the prescribed representatives in its connected
component. Each branch checks one exchange on the original points,
and uses the same two winning words in the normalized rows. -/
namespace Qwe.Rauzy.Seven.Fixed
open Qwe.PaperExchange Qwe.PaperExchange.SevenParity
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

variable {u v : Pairs} {i j : Bool}

theorem marked (i : Bool) : Vertex cycle (representative i) := by
  apply (PaperExchange.Entry.vertex_ok (g := graph77)).mp
  cases i <;> decide +kernel

/-- The certified graph has two components, each containing the indicated
representative. No computation of the parity of the input is used here.
Parity invariance along the resulting paths and the four summands on
the two representatives are applied in Seven.bases. -/
theorem select (a : Vertex cycle u) : ∃ i, Chain cycle u (representative i) := by
  obtain ⟨pos,le,_⟩ := Forest.valid graph77_forest a
  change graph77.col u ≤ 2 at le
  have labels (i) := (forest_classes i).2.2
  rcases (show graph77.col u = 1 ∨ graph77.col u = 2 by omega) with h | h
  · exact ⟨false,(Forest.components graph77_forest a (marked false)).mpr
      (h.trans (labels false).symm)⟩
  · exact ⟨true,(Forest.components graph77_forest a (marked true)).mpr
      (h.trans (labels true).symm)⟩

/-- Each segment records a bidirectional exchange with the same winners
on the numbered points and in the two rows. -/
inductive Walk : Pairs → Pairs → Prop
  | refl (u : Pairs) : Walk u u
  | cons {u v w : Pairs} : SevenParity.Step u v → Walk v w → Walk u w

private theorem join {p q r : Local.Row} {a b} (x : Local.Path p a q) (y : Local.Path q b r) :
    Local.Path p (b+a) r := by
  induction x with
  | stop => exact y
  | step h _ ih => exact .step h (ih y)

theorem Walk.paths (w : Walk u v) :
    PaperExchange.Path cycle (extension cycle u) (extension cycle v) ∧
    PaperExchange.Path cycle (extension cycle v) (extension cycle u) ∧
    ∃ a b, Local.Path (row u) a (row v) ∧ Local.Path (row v) b (row u) := by
  induction w with
  | refl => exact ⟨.refl _,.refl _,_,_,.stop _,.stop _⟩
  | cons first _ ih =>
    obtain ⟨_,_,_,f,_,g⟩ := first.common_words
    obtain ⟨p,q,_,_,a,b⟩ := ih
    exact ⟨first.go.trans p,q.trans first.back,_,_,join (Local.replay_path f) a,
      join b (Local.replay_path g)⟩

structure Covered (u : Pairs) : Prop where
  valid : Vertex cycle u
  follow : ∀ i, Chain cycle u (representative i) → Walk u (representative i)

theorem terminal (i : Bool) : Covered (representative i) := by
  refine ⟨marked i,fun j path => ?_⟩
  have h := Forest.constant graph77_forest path
  rw [(forest_classes i).2.2,(forest_classes j).2.2] at h
  have e : i = j := by cases i <;> cases j <;> first | rfl | contradiction
  subst j
  exact .refl _

def test (u v : Pairs) (e f a b : Nat) :=
  PaperExchange.Entry.vertex graph77 u &&
  FiveLift.testPair cycle u v e f (bits 48 a,bits 48 b) &&
  Local.replay (row u) (bits 48 a) == some (row v) &&
  Local.replay (row v) (bits 48 b) == some (row u)

theorem branch (e f a b : Nat) (parent : Covered v) (ok : test u v e f a b = true) :
    Covered u := by
  simp only [test,Bool.and_eq_true,beq_iff_eq] at ok
  obtain ⟨⟨⟨vu,trips⟩,go⟩,back⟩ := ok
  have valid := PaperExchange.Entry.vertex_ok.mp vu
  obtain ⟨p,q,h⟩ := FiveLift.pair_sound trips
  have edge : SevenParity.Step u v :=
    ⟨valid,parent.valid,h,replay_sound p parent.valid.2,replay_sound q valid.2,_,_,p,go,q,back⟩
  exact ⟨valid,fun i path => .cons edge (parent.follow i (edge.chain.symm.trans path))⟩

end Qwe.Rauzy.Seven.Fixed
