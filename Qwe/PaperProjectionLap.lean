import Qwe.PaperRound
import Qwe.SevenMoves

/-! §§8.2 and 11.1. The small projection need only have distinct
heads. Repeat its normalized loop through the order of the induced
permutation of points. This fixes the directed gaps and suffices
for a return up to signed renaming on the original state. -/
namespace Qwe.Rauzy.Paper

theorem projection_moves {s t u w : State} {as bs : List Act} {d : Expansion}
    {keep : Nat → Bool} (m : Projection.Model keep s t d) (v : Proper s)
    (n : t.1.length ≤ 7) (p : Path t as u) (q : Path u bs w) (e : Bare t w) :
    Proper (expandState d u) ∧ Seven.LiftBound (SmallSize.bound 7) s (expandState d u) ∧
      Seven.LiftBound (SmallSize.bound 7) (expandState d u) s := by
  obtain ⟨_,_,z,rep,eq⟩ := round_valid (p.append q) m.valid m.distinct e
  obtain ⟨_,ret,_,_⟩ := rep.realise
  obtain ⟨_,go,le⟩ := SmallSize.shorten m.valid p
  obtain ⟨_,back,le'⟩ := SmallSize.shorten (p.valid m.valid) (q.append ret)
  obtain ⟨_,a,_,_⟩ := m.lift v.1 go
  have big := a.valid v.1
  obtain ⟨_,b,_,_⟩ := back.lift d big
  have endEq : Equivalent (expandState d z) s := by
    rw [←m.exactRows]
    exact eq.expand (back.valid (p.valid m.valid)) (b.valid big) (by rw [m.exactRows]; exact v.1)
  have ir := endEq.symm.irred v.2.2
  rw [←p.length] at le'
  have valid : Valid (expandState d t) := by rw [m.exactRows]; exact v.1
  have start := (Seven.LiftBound.short go (Equivalent.refl _) (Nat.le_trans le (SmallSize.bound_mono n))).expand
    m.valid valid big
  have finish := (Seven.LiftBound.short back eq (Nat.le_trans le' (SmallSize.bound_mono n))).expand
    (p.valid m.valid) big valid
  rw [m.exactRows] at start finish
  exact ⟨⟨big,a.distinct v.2.1,b.irred big ir⟩,start,finish⟩

theorem projection_lap {s t u w : State} {as bs : List Act} {d : Expansion}
    {keep : Nat → Bool} (m : Projection.Model keep s t d) (v : Proper s)
    (n : t.1.length ≤ 7) (p : Path t as u) (q : Path u bs w) (e : Bare t w) :
    Proper (expandState d u) ∧ Cost (SmallSize.bound 7) s (expandState d u) ∧
      Cost (SmallSize.bound 7) (expandState d u) s := by
  obtain ⟨a,b,c⟩ := projection_moves m v n p q e
  exact ⟨a,b.cost v.1,c.cost a.1⟩

end Qwe.Rauzy.Paper
