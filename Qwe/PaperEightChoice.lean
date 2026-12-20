import Qwe.PaperEightTree

/-! Select a class over the input pair, then follow the common-lift
component to the prescribed output pair as in Finite Check 23(4). -/
namespace Qwe.Rauzy.EightPairs.Panel
open Qwe.PaperExchange Qwe.PaperExchange.Overlap Diagram Seven Parity

variable {F : Frame} {p : Nat → Point} {l r : Tag} {s : State}
    {g : Overlap.Table} {rows : Rows} {u v : Nat} {e f : EightPairs.Pair}

def available (g : Overlap.Table) :=
  (Link.domain g.k).all fun e =>
    let i := Link.encode e
    (options g.c).contains i && pairOf (2*i) == e && pairOf (2*i+1) == e

structure Options (g : Overlap.Table) (e : EightPairs.Pair) : Prop where
  allowed : Link.encode e ∈ options g.c
  first : pairOf (2*Link.encode e) = e
  second : pairOf (2*Link.encode e+1) = e

theorem options_of (avail : available g = true) (a : Admissible g.k e) :
    Options g e := by
  have x := List.all_eq_true.mp avail _ (Link.in_domain a)
  simp only [Bool.and_eq_true,List.contains_iff_mem,beq_iff_eq] at x
  exact ⟨x.1.1,x.1.2,x.2⟩

theorem Options.left (a : Options g e) : 2*Link.encode e ∈ g.nodeList :=
  List.mem_flatMap.mpr ⟨Link.encode e,a.allowed,by simp⟩

theorem Options.right (a : Options g e) : 2*Link.encode e+1 ∈ g.nodeList :=
  List.mem_flatMap.mpr ⟨Link.encode e,a.allowed,by simp⟩

namespace Context
variable (c : Context g rows F p l r)
include c

theorem initial (a : Options g e) (input : Port F (p e.1) (p e.2) s) (prop : Proper s)
    (uniq : Parity.Unique l r s) :
    ∃ i ∈ g.nodeList, Cost (SmallSize.bound 7) s (model F p g rows i) ∧
      Cost (SmallSize.bound 7) (model F p g rows i) s := by
  have sides : g.color (2*Link.encode e) ≠ g.color (2*Link.encode e+1) := by
    intro eq
    rcases eight_prescribe c.member a.left a.allowed with A|B
    · exact A.2 ((Overlap.Table.components (eight_checks c.member).1 a.left a.right).mpr eq)
    · exact B.2 (.refl a.left)
  have diff : I l r (model F p g rows (2*Link.encode e)) ≠
      I l r (model F p g rows (2*Link.encode e+1)) :=
    fun eq => sides (((c.info a.left).parity (c.info a.right) (c.both a.left a.right)).mp eq)
  have choose : ∃ i ∈ g.nodeList, pairOf i = e ∧ I l r s = I l r (model F p g rows i) := by
    by_cases eq : I l r s = I l r (model F p g rows (2*Link.encode e))
    · exact ⟨_,a.left,a.first,eq⟩
    exact ⟨_,a.right,a.second,by unfold I at *; omega⟩
  obtain ⟨i,h,eq,same⟩ := choose
  have entry := c.port h
  rw [eq] at entry
  obtain ⟨m,_,_,display,_⟩ := id input
  have b := Shared.pair ⟨F,m,_,c.reg,display,c.shown h⟩ prop ((c.info h).full F p) c.sl c.sr uniq
  exact ⟨i,h,(Port.iff input entry b c.reg).mp same⟩

theorem target (h : u ∈ g.nodeList) (b : Options g f) :
    ∃ i ∈ g.nodeList, pairOf i = f ∧ Overlap.Chain g u i := by
  rcases eight_prescribe c.member h b.allowed with A|B
  · exact ⟨_,b.left,b.first,A.1⟩
  · exact ⟨_,b.right,b.second,B.1⟩

theorem finish (a : Options g e) (b : Options g f)
    (input : Port F (p e.1) (p e.2) s) (prop : Proper s) (uniq : Parity.Unique l r s) :
    ∃ t, Proper t ∧ Port F (p f.1) (p f.2) t ∧
      Cost (17 * SmallSize.bound 7) s t ∧ Cost (17 * SmallSize.bound 7) t s := by
  obtain ⟨i,h,fw,bw⟩ := c.initial a input prop uniq
  obtain ⟨j,k,eq,path⟩ := c.target h b
  have output := c.port k
  rw [eq] at output
  obtain ⟨x,y⟩ := c.join h k path
  rw [show 17 = 16+1 by rfl,Nat.succ_mul]
  exact ⟨_,(c.info k).full F p,output,by rw [Nat.add_comm]; exact fw.trans x,y.trans bw⟩

end Context
end Qwe.Rauzy.EightPairs.Panel
