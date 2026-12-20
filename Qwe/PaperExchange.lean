import Qwe.PaperExchangeResults
import Qwe.PaperExchange82
import Qwe.PaperExchange83
import Qwe.PaperExchange84
import Qwe.PaperExchange85
import Qwe.PaperExchange86
import Qwe.PaperExchange87
import Qwe.PaperExchange88

/-!
# Finite check 23, Appendix A.2 and the path of §10.3

The state space here is the numbered point model of Appendix A.1.
For a diagram of type (k,n-k) the table has suffix nk, with nn
for a single cycle. Edge e={x,y}, x<y, is encoded as x+16*y.
Sets of disjoint edges are enumerated in decreasing byte order.

* five_clear, type41_all, five_counts and thirteen_rows cover the
  directed searches, including the requirement on the two tails.
* corresponding_paths proves that each incidence used on six and
  seven names has the two required directed five-name paths.
* six_alternative, six_counts, entry14 and fourteen_step_bridge
  cover the exceptional component and the additional directed path.
* seven_parity, seven_target and seven_counts are on fixed points.
* eight_prescribe and eight_counts concern common lifts along the
  ten specified triples. They compare the entire matching and exit.

The finite checks stand independently of the unbounded proofs in
Qwe.Rauzy.Seven. They do not assert a formal identification of these
two representations of the projected states.
-/
namespace Qwe.PaperExchange

theorem five_counts :
    five2.sizes = [18] ∧ five3.sizes = [5,5,5,5] ∧
    five4.sizes = [14] ∧ five5.sizes = [7,8] :=
  ⟨five2_verified.2, five3_verified.2, five4_verified.2, five5_verified.2⟩

theorem six_counts :
    six.map (fun g => counts g (scan g).2) =
      [[(148,148,36),(148,148,36)], [(150,150,66),(168,168,54)],
       [(154,154,62),(154,154,62)], [(112,112,60),(128,128,48)],
       [(16,0,0),(124,124,48),(201,138,54)]] := by
  simp only [six,List.map_cons,List.map_nil,graph62_counts,graph63_counts,
    graph64_counts,graph65_counts,graph66_counts]

theorem seven_counts :
    (counts graph77 (scan graph77).2).map (fun t => (t.1,t.2.1)) =
      [(3357,48),(3454,54)] := by
  rw [graph77_counts]
  rfl

def eight := [eight2,eight3,eight4,eight5,eight6,eight7,eight8]

theorem eight_checks {g : Overlap.Table} (h : g ∈ eight) :
    g.Certified ∧ g.covers = true := by
  simp [eight] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨eight2_check,eight2_counts.2.2⟩
  · exact ⟨eight3_check,eight3_counts.2.2⟩
  · exact ⟨eight4_check,eight4_counts.2.2⟩
  · exact ⟨eight5_check,eight5_counts.2.2⟩
  · exact ⟨eight6_check,eight6_counts.2.2⟩
  · exact ⟨eight7_check,eight7_counts.2.2⟩
  · exact ⟨eight8_check,eight8_counts.2.2⟩

theorem eight_prescribe {g : Overlap.Table} (h : g ∈ eight) {u e : Nat}
    (start : u ∈ g.nodeList) (dest : e ∈ Overlap.options g.c) :
    (Overlap.Chain g u (2*e) ∧ ¬Overlap.Chain g u (2*e+1)) ∨
    (Overlap.Chain g u (2*e+1) ∧ ¬Overlap.Chain g u (2*e)) :=
  Overlap.Table.prescribe (eight_checks h).1 (eight_checks h).2 start dest

theorem eight_counts :
    eight.map (fun g => ((Overlap.options g.c).length,g.size)) =
      [(36,312),(50,660),(56,768),(54,672),(44,364),(26,56),(48,592)] := by
  simp only [eight,List.map_cons,List.map_nil,
    eight2_counts.1,eight2_counts.2.1,eight3_counts.1,eight3_counts.2.1,
    eight4_counts.1,eight4_counts.2.1,eight5_counts.1,eight5_counts.2.1,
    eight6_counts.1,eight6_counts.2.1,eight7_counts.1,eight7_counts.2.1,
    eight8_counts.1,eight8_counts.2.1]

def Part1 := (∀ g ∈ small, ∀ e, g.Valid e →
    ∃ r, g.Valid r ∧ clear g.c [r] = true ∧ g.Access e r ∧ g.Access r e) ∧
    ∀ e f, five4.Valid e → five4.Valid f → five4.Access e f

def Part2 := ∀ u, Vertex graph66.c u → clear graph66.c u = true →
    twisted graph66.c u = false →
    diffThree graph66.c u = true ∨ ∃ v, Chain graph66.c u v ∧ ready graph66.c v = true

def Part3 := (∀ u v, Vertex graph77.c u → Vertex graph77.c v →
    (Chain graph77.c u v ↔ parity graph77.c (extension graph77.c u) =
      parity graph77.c (extension graph77.c v))) ∧
    ∀ u, Vertex graph77.c u → ∃ v, Chain graph77.c u v ∧ target graph77.c v = true

def Part4 := ∀ g ∈ eight, ∀ u ∈ g.nodeList, ∀ e ∈ Overlap.options g.c,
    Overlap.Chain g u (2*e) ∨ Overlap.Chain g u (2*e+1)

theorem finiteCheck23 : Part1 ∧ Part2 ∧ Part3 ∧ Part4 := by
  refine ⟨⟨fun _ h _ => five_clear h, fun _ _ => type41_all⟩,?_,
    ⟨fun _ _ => seven_parity,fun _ => seven_target⟩,?_⟩
  · intro u v cl _
    rcases six_alternative (g:=graph66) (by simp [six]) v with a|b
    · exact Or.inr a
    · exact Or.inl (b.2.2 cl)
  · intro g h _ x _ he
    rcases eight_prescribe h x he with a|b
    · exact Or.inl a.1
    · exact Or.inr b.1

end Qwe.PaperExchange
