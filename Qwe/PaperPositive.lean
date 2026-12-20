import Qwe.Positive
import Qwe.PositiveCore
import Qwe.RauzyBound

/-!
§7 and §13.4, with the diameter theorem used by the manuscript as
an explicit argument.  This file does not use the independent diameter
proof in PositiveComplete. Here the regular equations have no constants
and every variable occurs once on each side.
-/
namespace Qwe.Rauzy.Paper
open Plain

/-- Day–Manea, Definition 4.1 on permutations. Prefix equality here
is equality of sets of variables, irrespective of their order. -/
def BasicRegular (e : Eqn) : Prop :=
  ∃ u v : List Nat, e = plainEq u v ∧ u.Nodup ∧ u.Perm v ∧
    ∀ a b c d : List Nat, u = a ++ c → v = b ++ d →
      a ≠ [] → b ≠ [] → c ≠ [] → d ≠ [] →
      (∀ i, i ∈ a ↔ i ∈ b) → False

theorem basic {u v : List Nat} (h : Basic u v) (ns : NoSplit u v) :
    BasicRegular (plainEq u v) := by
  refine ⟨u,v,rfl,h.nodup,h.perm,?_⟩
  intro a b c d hu hv ha _ hc _ same
  have na := (List.nodup_append.mp (hu ▸ h.nodup : (a ++ c).Nodup)).1
  have nb := (List.nodup_append.mp (hv ▸ h.perm.nodup h.nodup : (b ++ d).Nodup)).1
  have perm : a.Perm b := List.perm_ext_iff_of_nodup na nb |>.mpr same
  exact hc (ns a b c d hu hv perm ha)

/-- Corollary 4.3, in the direction needed here. The lemma applies
to every prefix of a path, including its endpoints. -/
theorem preserve {u v : List Nat} {f : Eqn} {k : Nat}
    (h : Basic u v) (ns : NoSplit u v) (p : EqualSteps k (plainEq u v) f) :
    BasicRegular f := by
  obtain ⟨w,z,rfl,r⟩ := walk_of_equal h p
  exact basic (r.basic h) (r.ns h ns)

/-- Theorem 8.11, restricted to reachability from the basic equation
in the length-preserving graph. The bound is uniform in both endpoints.
The constant is a parameter, never an axiom. -/
def Diameter811 (C : Nat) : Prop :=
  ∀ e f : Eqn, BasicRegular e → BasicRegular f → 4 ≤ Qwe.size e →
    (∃ k, EqualSteps k e f) → ∃ j ≤ C * Qwe.size e ^ 10, EqualSteps j e f

theorem from_diameter {C : Nat} (diam : Diameter811 C) : DayManea C := by
  intro u v two nd perm ns f k p
  have h : Basic u v := ⟨nd,perm⟩
  have len : 4 ≤ Qwe.size (plainEq u v) := by
    simp only [Qwe.size,plainEq,List.length_map,←perm.length_eq]
    omega
  exact diam _ _ (basic h ns) (preserve h ns p) len ⟨k,p⟩

/-- §7. Names are fixed, and the endpoints agree including directed gaps. -/
theorem lemma22 {C : Nat} (diam : Diameter811 C) {s t : State} {as : List Act}
    (v : Valid s) (d : Distinct s) (a : AllPos s) (p : Path s as t) :
    ∃ bs, Path s bs t ∧ OnlyS bs ∧ runs bs ≤ C * (2*s.1.length)^10 :=
  positive_exact (from_diameter diam) v d a p

/-- §13.4. Projection to the positive names, restriction to the first
component and lifting with the two possible incomplete end runs. -/
theorem lemma17_2 {C : Nat} (diam : Diameter811 C) {s t : State} {as : List Act}
    (v : Valid s) (p : Path s as t) (a : OnlyS as) :
    ∃ bs, Path s bs t ∧ OnlyS bs ∧ runs bs ≤ C * (2*s.1.length)^10 + 2 :=
  onlyS_exact (from_diameter diam) v p a

end Qwe.Rauzy.Paper
