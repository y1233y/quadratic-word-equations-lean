import Qwe.ShuffleBoard
import Qwe.ChainsEquiv

/-! Reattach the chain lists after the contracted move. A checked
renaming returns the expanded pair to canonical auxiliary names. -/
namespace Qwe.Rauzy.Shuffle
open Chains
namespace Board

variable (c : Board) {D E : Deck} {r d : Links}

def Agree (E : Deck) (x : Cell) (r : Links) : Prop :=
  ∀ b, Strand.gaps b r = Strand.gaps b (strand E x).ps

def Unchanged (D E : Deck) : Prop :=
  ∀ i, i ≠ c.x.name → i ≠ c.y.name → D.links i = E.links i

private theorem restore (D : Deck) (E : Deck) (x : Cell) (b : Bool) (r : Links)
    (ok : Agree E x r) :
    Strand.gaps b ((Strand.mk r (strand D x).last).face x.sign).ps =
      Strand.gaps b (E.links x.name) := by
  rw [Strand.face_gaps,ok b,strand,Strand.face_gaps,Strand.orient]
  simp [Strand.dir]

theorem change_gaps (x : Agree E c.x r) (y : Agree E c.y d) (h : c.Unchanged D E)
    (i : Nat) (b : Bool) : Strand.gaps b ((c.changeDeck D r d).links i) =
      Strand.gaps b (E.links i) := by
  by_cases hi : i = c.x.name
  · subst i
    simp only [changeDeck,heads,↓reduceIte]
    exact restore D E c.x b r x
  by_cases hj : i = c.y.name
  · subst i
    simp only [changeDeck,heads,ite_eq_right hi,↓reduceIte]
    exact restore D E c.y b d y
  simp [changeDeck,heads,hi,hj,h i hi hj]

theorem step_equiv (v : Valid c.output) (w : Valid ((c.changeDeck D r d).expand c.output))
    (nd : E.Disjoint c.output.1) (x : Agree E c.x r) (y : Agree E c.y d)
    (h : c.Unchanged D E) :
    Equivalent ((c.changeDeck D r d).expand c.output) (E.expand c.output) := by
  apply Deck.equiv v ((c.changeDeck D r d).disjoint_of_expanded w) nd
  intro b z _
  rw [Deck.read_gaps,Deck.read_gaps]
  have eq := c.change_gaps x y h z.name b
  unfold Strand.gaps at eq
  rw [eq]

theorem step (v : Valid c.input) (m : Turn c.input false c.output)
    (vd : D.Disjoint c.input.1) (ve : E.Disjoint c.input.1)
    {bs : List Bool}
    (plan : Plan (strand D c.x).ps (strand D c.y).ps bs false d r)
    (x : Agree E c.x r) (y : Agree E c.y d) (same : c.Unchanged D E) :
    ∃ as t, Path (D.expand c.input) as t ∧ Equivalent t (E.expand c.output) ∧
      as.map Prod.fst = bs ++ [false] ∧ as.length < (D.expand c.input).1.length := by
  have turn : Move c.input (Shuffle.step c.input false) c.output := ⟨m,rfl⟩
  have ok := c.legal D (c.not_empty turn.distinct)
  have v' := D.valid v vd
  have z := plan_path plan (by rwa [←c.expand_input D]) ok
  rw [←c.expand_input D,←c.expand_output D r d v] at z
  obtain ⟨as,h,e,le⟩ := z
  exact ⟨_,_,h,c.step_equiv (turn.valid v) (h.valid v') ve x y same,e,le⟩

theorem all_bottom (q : Links) : Mix [] q (List.replicate q.length false) q := by
  induction q with
  | nil => exact .nil
  | cons _ q ih => rw [List.length_cons,List.replicate_succ]; exact .bottom ih

theorem transport (v : Valid c.input) (m : Turn c.input false c.output)
    (vd : D.Disjoint c.input.1) :
    ∃ as t, Path (D.expand c.input) as t ∧ Equivalent t (D.expand c.output) ∧
      as.map Prod.fst = List.replicate ((strand D c.y).ps.length+1) false ∧
      as.length < (D.expand c.input).1.length := by
  have z := c.step v m vd vd (Plan.top (r := (strand D c.x).ps)
    (all_bottom (strand D c.y).ps)) (fun _ => rfl) (fun _ => rfl) (fun _ _ _ => rfl)
  rwa [List.replicate_succ']

end Board
end Qwe.Rauzy.Shuffle
