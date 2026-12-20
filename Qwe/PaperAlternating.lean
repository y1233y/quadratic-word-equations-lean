import Qwe.PaperCycleWalk
import Qwe.RootAux

/-! Count one cycle by alternating top and bottom edges, starting at
the root. The proof uses the visited points, with no matrix criterion. -/
namespace Qwe.Rauzy.CycleWalk
open Diagram Marked

def pinsFor (s : State) : Place :=
  let head := fun r : Row => (r.head?.map fun x => (x.name,x.sign)).getD (0,false)
  place (head s.1) (head s.2)

def rows (s : State) : Frame :=
  ⟨none,Diagram.gaps (pinsFor s) none s.1,Diagram.gaps (pinsFor s) none s.2⟩

def alternating (F : Frame) (x : Point) (b : Bool) : Nat → List Point
  | 0 => []
  | k+1 => let y := Trace.G F b x
           y :: alternating F y (!b) k

def test (s : State) : Bool :=
  let F := rows s
  let l := alternating F none false (2*s.1.length - 1)
  initial (pinsFor s) none s.1 == initial (pinsFor s) none s.2 &&
    decide (F.top.map Prod.fst).Nodup && decide (F.bottom.map Prod.fst).Nodup &&
    decide ((F.top.map Prod.fst).Perm (F.bottom.map Prod.fst)) &&
    follows F none l && F.points.all (none :: l).contains

theorem test_one {s : State} (v : Proper s) (ok : test s = true) : cycles s = 1 := by
  simp only [test,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨⟨eq,top⟩,bot⟩,shared⟩,walk⟩,cover⟩ := ok
  exact one v (F := rows s) (m := pinsFor s) ⟨eq,.refl _,.refl _⟩
    ⟨top,bot,shared⟩ _ _ walk cover

end Qwe.Rauzy.CycleWalk
