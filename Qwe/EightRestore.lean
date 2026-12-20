import Qwe.SevenCoordinates
import Qwe.EightAdmit
import Qwe.EightInverse

/-! Open the seven-name base by restoring one noninitial pair.
The root cycle and, when needed, the cycle through the other end
of the pair give the numbering. The inverse-insertion tests remain
separate checks and do not enter either proof. -/
namespace Qwe.Rauzy.EightPairs
open Diagram Seven.Fuse

variable {i : Nat} {F G : Frame} {x y : Point} {D : Expansion}
  {m l : Place} {s t : State}

/-- §8.2. A name in just one tail may touch a single root neighbour. -/
theorem enumerate_cut_arm (c : Cut F x y i G D) (r : Regular F) (h : Displays F m s)
    (d : Displays G l t) (q : Marked.Q t)
    (safe : (x ≠ Diagram.T F F.root ∧ y ≠ Diagram.T F F.root) ∨
            (x ≠ Diagram.B F F.root ∧ y ≠ Diagram.B F F.root)) :
    ∃ k p, 2 ≤ k ∧ k ≤ 8 ∧ Coordinates F 8 k p ∧
      ∃ e, Admissible k e ∧ ((p e.1 = x ∧ p e.2 = y) ∨ (p e.1 = y ∧ p e.2 = x)) := by
  obtain ⟨k,p,lo,hi,coord⟩ := opened_cycles c r h d q safe
  exact ⟨k,p,lo,hi,coord,coord.restored r h.reversible lo hi c d q safe⟩

/-- §9.2. Both root neighbours survive when the tails were empty. -/
theorem enumerate_cut_candidate (c : Cut F x y i G D) (r : Regular F) (h : Displays F m s)
    (d : Displays G l t) (q : Marked.Q t)
    (hx : x ≠ F.root ∧ x ≠ Diagram.T F F.root ∧ x ≠ Diagram.B F F.root)
    (hy : y ≠ F.root ∧ y ≠ Diagram.T F F.root ∧ y ≠ Diagram.B F F.root) :
    ∃ k p, 2 ≤ k ∧ k ≤ 8 ∧ Coordinates F 8 k p ∧
      ∃ e, Candidate k e ∧ ((p e.1 = x ∧ p e.2 = y) ∨ (p e.1 = y ∧ p e.2 = x)) := by
  obtain ⟨k,p,lo,hi,coord,e,ae,ord⟩ := enumerate_cut_arm c r h d q (.inl ⟨hx.2.1,hy.2.1⟩)
  have avoid {j : Nat} (nx : x ≠ p j) (ny : y ≠ p j) : Avoid e j := by
    rcases ord with ⟨a,b⟩|⟨a,b⟩
    · exact ⟨mt (congrArg p) (a.symm ▸ nx),mt (congrArg p) (b.symm ▸ ny)⟩
    · exact ⟨mt (congrArg p) (a.symm ▸ ny),mt (congrArg p) (b.symm ▸ nx)⟩
  have top : p 1 = Diagram.T F F.root := by rw [←coord.root,coord.top _ (by decide)]; rfl
  have bot : p (2*k-1) = Diagram.B F F.root := by rw [←coord.root,coord.bottom _ (by decide)]; rfl
  exact ⟨k,p,lo,hi,coord,e,⟨ae,avoid (top.symm ▸ hx.2.1) (top.symm ▸ hy.2.1),
    avoid (bot.symm ▸ hx.2.2) (bot.symm ▸ hy.2.2)⟩,ord⟩

theorem enumerate_cut (c : Cut F x y i G D) (r : Regular F) (h : Displays F m s)
    (d : Displays G l t) (q : Marked.Q t)
    (hx : x ≠ F.root ∧ x ≠ Diagram.T F F.root ∧ x ≠ Diagram.B F F.root)
    (hy : y ≠ F.root ∧ y ≠ Diagram.T F F.root ∧ y ≠ Diagram.B F F.root) :
    ∃ k p, 2 ≤ k ∧ k ≤ 8 ∧ Coordinates F 8 k p :=
  opened_cycles c r h d q (.inl ⟨hx.2.1,hy.2.1⟩)

end Qwe.Rauzy.EightPairs
