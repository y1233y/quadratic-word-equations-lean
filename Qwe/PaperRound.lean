import Qwe.PaperAction
import Qwe.SevenBlank
import Qwe.EquivalentExpand

/-! §6.2. Repeat the given word through the order of its
rooted automorphism. For a single alternating cycle it fixes every
point, and thus every directed gap, after the first lap. -/
namespace Qwe.Rauzy.Paper
open Diagram Marked Round
variable {s t : State} {as : List Act}

/-- A reducible projection with distinct heads has the same permutation
bound. This is the form needed by Definition 31. -/
theorem round_valid (p : Path s as t) (v : Valid s) (distinct : Distinct s) (h : Bare s t) :
    ∃ j, j+1 ≤ factorial (2*s.1.length) ∧ ∃ w, Repeats as j t w ∧ Equivalent w s :=
  laps_valid p v distinct h

/-- The given path is the first copy. Only additional copies are counted
in j. All the directed gaps in the final state agree with the originals. -/
theorem round (p : Path s as t) (v : Proper s) (h : Bare s t) :
    ∃ j, j+1 ≤ factorial (2*s.1.length) ∧ ∃ w, Repeats as j t w ∧ Equivalent w s :=
  laps p v h

theorem one_cycle (p : Path s as t) (v : Proper s) (h : Bare s t)
    (one : cycles s = 1) : Equivalent t s := by
  obtain ⟨r,_,m,d⟩ := frame_ok v.1 v.2.1
  obtain ⟨_,e,_⟩ := path_formula d v.1 p
  exact (cycle_rigid r (connected_of_one_cycle v one d r) v (h.proper v) d e h).symm

theorem round_lift (p : Path s as t) (v : Proper s) (h : Bare s t)
    (d : Expansion) (big : Valid (expandState d s)) :
    ∃ bs cs z, Path (expandState d s) bs (expandState d t) ∧
      Path (expandState d t) cs z ∧ Equivalent z (expandState d s) ∧
      runs bs = runs as ∧ runs (bs ++ cs) ≤
        (if cycles s = 1 then 1 else factorial (2*s.1.length)) * runs as := by
  obtain ⟨bs,r,e,_⟩ := p.lift d big
  by_cases one : cycles s = 1
  · refine ⟨bs,[],_,r,.nil _,(one_cycle p v h one).expand (p.valid v.1) (r.valid big) big,e,?_⟩
    simp [one,e]
  obtain ⟨j,cap,w,ret,eq⟩ := round p v h
  obtain ⟨es,q,_,le⟩ := ret.realise
  obtain ⟨cs,g,f,_⟩ := q.lift d (r.valid big)
  refine ⟨bs,cs,_,r,g,eq.expand (q.valid (p.valid v.1)) (g.valid (r.valid big)) big,e,
    Nat.le_trans (runs_append_le bs cs) ?_⟩
  rw [e,f,ite_eq_right one]
  apply Nat.le_trans _ (Nat.mul_le_mul_right _ cap)
  rw [Nat.succ_mul]
  omega

end Qwe.Rauzy.Paper
