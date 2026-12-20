import Qwe.AssemblySplit
import Qwe.GapLabels

/-!
# Structural hypotheses for Proposition 11

The four hypotheses are the two parts of the base lemma, the two parts
of the entry lemma, the representative lemma and the no-return lemma.
The predicates for the diagrams are parameters. Their geometric proofs
are separate obligations.

Only seven-marked states in a single undirected component ever need
to be compared. This is the instance of the fixed-matching, equal-parity
hypothesis in §6.5. A zigzag of directed paths transports the labels and
the parity either way. The zigzag is *not* used as a directed path.
-/

namespace Qwe.Rauzy

def Proper (s : State) : Prop := Valid s ∧ Distinct s ∧ Irred s

def Labelled (s : State) := ∃ u : State, Valid u ∧ tagged u = s

def Start (root : State) := Proper root ∧ Labelled root

/-- Connected by a zigzag of ordinary paths, allowing the prescribed
    changes of names and reference signs at their ends. -/
inductive Linked : State → State → Prop where
  | refl (s : State) : Linked s s
  | edge {s t : State} {k : Nat} : Proper s → Proper t → Cost k s t → Linked s t
  | symm {s t : State} : Linked s t → Linked t s
  | trans {s t u : State} : Linked s t → Linked t u → Linked s u

/-- The frame and parity invariants can each be transported this way.
    No choice of a global numbering of indistinguishable gaps is needed. -/
theorem Linked.invariant {s t : State} (h : Linked s t) {A : Type} (f : State → A)
    (preserved : ∀ {u v : State} {k : Nat}, Proper u → Proper v → Cost k u v → f u = f v) :
    f s = f t := by
  induction h with
  | refl => rfl
  | edge a b c => exact preserved a b c
  | symm _ ih => exact ih.symm
  | trans _ _ ih jh => exact ih.trans jh

def Region (root s : State) : Prop :=
  Proper s ∧ s.1.length = root.1.length ∧ Linked root s

def conditionA (s : State) := Negative.ConditionA (forget s)

def BothNegative (s : State) :=
  Negative.negative (forget s) ((names s.1).headD 0) = true ∧
  Negative.negative (forget s) ((names s.2).headD 0) = true

theorem Move.bothNegative {s t : State} {a : Act} (d : Move s a t)
    (r : a.2.isR = true) : BothNegative s := by
  rw [d.2] at r
  unfold BothNegative Negative.negative Rauzy.forget strip
  cases h : a.1 with
  | false => simpa [h,event,Negative.Event.isR,Negative.event] using r
  | true =>
    rw [h,Negative.Event.isR,Bool.and_eq_true] at r
    exact ⟨bne_comm.trans r.2,bne_comm.trans r.1⟩

structure Geometry where
  mu : State → Nat
  four : State → Prop
  seven : State → Prop
  C₀ : Nat
  C₁ : Nat
  order : C₀ ≤ C₁

namespace Geometry

variable (G : Geometry)

/-- The round trip for a four-marked state and the two radii for
    reaching a visit from a seven-marked state. -/
def X (s : State) :=
  ∃ q, Proper q ∧ G.four q ∧ Cost (G.C₀ * s.1.length) s q ∧ Cost (G.C₀ * s.1.length) q s

def fromSeven (c : Nat) (s : State) :=
  ∃ q, Proper q ∧ G.seven q ∧ Cost (c * s.1.length) q s

def Y (s : State) := G.fromSeven G.C₀ s
def Yplus (s : State) := G.fromSeven G.C₁ s

/-- Lemma 17, the small-rank clause. -/
def Small (K : Nat) : Prop :=
  ∀ {s t : State} {as : List Act}, Valid s → Distinct s → Irred t → Path s as t →
    Labelled s → G.mu s ≤ 5 → Cost (K * s.1.length ^ 2) s t

/-- Lemma 19(1), at the source of an R move. The two head signs are
    recorded by that event as part of the move. -/
def Entry (K : Nat) : Prop :=
  ∀ {root s : State}, Start root → 6 ≤ G.mu root →
    Region root s → BothNegative s → ¬conditionA s →
    ∃ q, Proper q ∧ G.seven q ∧ Cost (K * s.1.length) s q

/-- Lemma 19(2), for the two marked states linked through the old path. -/
def Connect (K : Nat) : Prop :=
  ∀ {root s t : State}, Start root → 6 ≤ G.mu root → Proper s → Proper t →
    Linked root s → Linked s t → G.seven s → G.seven t → Cost (K * root.1.length) s t

/-- Lemma 20, choosing a single finite set for the whole component. -/
def Representatives (K : Nat) : Prop :=
  ∀ root, Start root → 6 ≤ G.mu root →
    ∃ pool : List State, pool.length ≤ K * root.1.length ∧
      ∀ s, Region root s → G.X s → ¬G.Yplus s →
      ∃ q ∈ pool, Cost (K * root.1.length) s q ∧ Cost (K * root.1.length) q s

/-- Lemma 21. For counting, it suffices that the loser does not appear
    at either head of a later event. -/
def NoReturn : Prop :=
  ∀ {root s t : State} {as : List Act}, Start root → 6 ≤ G.mu root →
    Along (fun u => Region root u ∧ ¬conditionA u ∧ ¬G.X u ∧ ¬G.Y u) s as t →
    Negative.NoReturn (as.map Prod.snd)

end Geometry

/-- Lemma 17, the positive-winner clause. -/
def PositiveBound (K : Nat) : Prop :=
  ∀ {s t : State} {as : List Act}, Valid s → Distinct s → Irred t → Path s as t →
    OnlyS as → Cost (K * s.1.length ^ 10) s t

structure Structural (G : Geometry) (K : Nat) : Prop where
  radius : G.C₁ ≤ K
  small : G.Small K
  positive : PositiveBound K
  entry : G.Entry K
  connect : G.Connect K
  representatives : G.Representatives K
  noReturn : G.NoReturn

end Qwe.Rauzy
