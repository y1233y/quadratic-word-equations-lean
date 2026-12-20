import Qwe.NearData
import Qwe.PaperAlternating

/-! Appendix A.5. For each of the six rows, check the incoming word,
the five retained positions, the projected row z and the deletion at i.
Only z needs the irreducibility and single-cycle tests. -/
namespace Qwe.Rauzy.Near.TripleCheck
open Finite Marked Promote

structure Example where
  v : Local.Row
  w : Local.Row
  wins : List Bool
  keep : List Nat
  z : Local.Row
  i : Nat

def examples : List Example := [
  ⟨[7,4,6,5,-2,-3,1], [6,-2,4,-5,7,-3,1], [false,false,true,false,true,true,false],
    [1,2,3,4,6], [5,-2,4,-3,1], 4⟩,
  ⟨[7,5,4,6,-2,-3,1], [5,-6,7,-3,-4,-2,1], [true,false,true,true,true,false],
    [1,2,3,4,5], [5,-3,-4,-2,1], 2⟩,
  ⟨[7,-2,3,5,4,-6,1], [7,-3,4,-6,1,5,2], [false,false,true,false,false],
    [1,3,5,6,7], [5,-2,-4,1,3], 3⟩,
  ⟨[7,-2,4,3,5,-6,1], [7,-3,5,-6,1,4,2], [false,false,true,false,false],
    [1,3,4,6,7], [5,-2,-4,1,3], 3⟩,
  ⟨[7,-5,-6,2,4,3,1], [7,-2,-6,3,-4,1,5], [true,true,false,true,false,false,true],
    [1,2,3,6,7], [5,-2,-4,3,1], 3⟩,
  ⟨[7,-5,-6,3,2,4,1], [7,-6,-4,-5,1,-2,3], [false,true,false,false,false,true],
    [1,2,4,5,7], [5,-3,-4,1,-2], 2⟩]

def test (e : Example) :=
  Local.valid e.v && e.v.length ≤ 7 && Local.valid e.w && e.w.length == e.v.length &&
    e.wins.length ≤ 7 && Local.replay e.w e.wins == some e.v &&
    Local.project e.w e.keep == some e.z && Local.five e.z ((Local.indices 5).erase e.i) &&
    CycleWalk.test (state e.z)

theorem verified : examples.map Example.v = triples ∧ examples.all test = true := by
  decide +kernel

/-- The second alternative of the test in Definition 31. -/
def Second (p : Local.Row) :=
  Local.valid p = true ∧ p.length ≤ 7 ∧
    ∃ w, Local.valid w = true ∧ w.length = p.length ∧ Local.ShortPath w p ∧
      ∃ k r h, Local.project w k = some r ∧ Local.five r h = true ∧
        (Proper (state r) → cycles (state r) = 1)

variable {p : Local.Row} {s t : State}

theorem second (h : p ∈ triples) : Second p := by
  rw [←verified.1] at h
  obtain ⟨e,m,rfl⟩ := List.mem_map.mp h
  have ok := List.all_eq_true.mp verified.2 _ m
  simp only [test,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at ok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨v,sz⟩,w⟩,eq⟩,len⟩,path⟩,project⟩,five⟩,tour⟩ := ok
  exact ⟨v,sz,e.w,w,eq,⟨_,Nat.le_trans len (by decide),Local.replay_path path⟩,_,_,_,project,five,
    fun v => CycleWalk.test_one v tour⟩

theorem passes (h : p ∈ triples) : Local.Passes p := by
  obtain ⟨v,len,w,vw,sz,q,k,r,l,project,five,_⟩ := second h
  exact ⟨v,len,w,vw,sz,q,.inr ⟨k,r,l,project,five⟩⟩

theorem incoming (h : p ∈ triples) : IncomingFive p := by
  obtain ⟨_,_,w,vw,_,run,k,r,l,project,five,cycle⟩ := second h
  have pos : 0 < w.length := by
    cases w with
    | nil => simp [Local.valid,Local.firstName] at vw
    | cons => simp
  obtain ⟨vr,act⟩ := fivePattern_of_cycle five cycle
  exact ⟨w,_,vw,run,vr,act,selected (valid_of_local vw) pos project⟩

theorem lift (v : Proper s) (hi : 6 ≤ mu s) (pr : Projects s t)
    (eq : Bare (state p) t) (h : p ∈ triples) :
    ∃ z, Proper z ∧ seven z ∧ Cost ((fiveCost+12)*s.1.length) z s := by
  obtain ⟨r,vr,act,cost⟩ := through_five v pr eq (incoming h)
  have high := Marked.high (Linked.edge vr v cost).symm hi
  obtain ⟨z,vz,sz,_,back⟩ := cycle_round vr high act
  refine ⟨_,vz,sz,(back.cost.trans cost).mono ?_⟩
  rw [length cost,Nat.add_mul]
  exact Nat.add_le_add_left (Nat.le_mul_of_pos_right _ (positive v)) _

end Qwe.Rauzy.Near.TripleCheck
