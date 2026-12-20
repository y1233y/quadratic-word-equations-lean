import Qwe.PaperEightReading
import Qwe.PaperEightRoute

/-! Realize the two spanning trees in the common-lift graph of
Appendix A.2. A node carries the signed reading of its lift to the
parent. Two consecutive readings use the very same removed pair at
their common node, so one application of the seven-name result joins
them. At either root an incident lift serves as the final reading. -/
namespace Qwe.Rauzy.EightPairs.Panel
open Qwe.PaperExchange Qwe.PaperExchange.Overlap Diagram Seven Parity

variable {F : Frame} {p : Nat → Point} {l r : Tag} {s : State}
    {g : Overlap.Table} {rows : Rows} {u v : Nat} {e f : EightPairs.Pair}

structure Context (g : Overlap.Table) (rows : Rows) (F : Frame)
    (p : Nat → Point) (l r : Tag) : Prop where
  member : g ∈ eight
  checked : Checked g rows
  lo : 2 ≤ g.k
  hi : g.k ≤ 8
  coord : Coordinates F 8 g.k p
  reg : Regular F
  rev : Reversible F
  sl : Parity.Stable l
  sr : Parity.Stable r
  seed : ∃ m t, Displays F m t ∧ Parity.Unique l r t

def model (F : Frame) (p : Nat → Point) (g : Overlap.Table) (rows : Rows) (u : Nat) :=
  real F p g.k (rows u)

namespace Context
variable (c : Context g rows F p l r)
include c

theorem info (h : u ∈ g.nodeList) : Reading g u (rows u) :=
  reading c.lo c.hi (c.checked u h)

theorem shown (h : u ∈ g.nodeList) :
    Displays F (relocate p (place (rows u))) (model F p g rows u) :=
  (c.info h).shown c.coord c.reg c.rev c.lo c.hi

theorem unique (h : u ∈ g.nodeList) : Parity.Unique l r (model F p g rows u) := by
  obtain ⟨m,t,d,uniq⟩ := c.seed
  exact Shared.unique ⟨F,m,_,c.reg,d,c.shown h⟩ c.sl c.sr uniq

theorem both (h : u ∈ g.nodeList) (j : v ∈ g.nodeList) :
    PairOn l r (model F p g rows u) (model F p g rows v) :=
  Shared.pair ⟨F,_,_,c.reg,c.shown h,c.shown j⟩ ((c.info h).full F p)
    ((c.info j).full F p) c.sl c.sr (c.unique h)

theorem port (h : u ∈ g.nodeList) :
    Port F (p (pairOf u).1) (p (pairOf u).2) (model F p g rows u) :=
  (c.info h).port c.coord c.reg c.rev c.lo c.hi (c.unique h) (c.info h).own

theorem to_root (h : u ∈ g.nodeList) :
    Cost (g.d u * SmallSize.bound 7) (model F p g rows u) (model F p g rows (g.root u)) ∧
    Cost (g.d u * SmallSize.bound 7) (model F p g rows (g.root u)) (model F p g rows u) := by
  generalize eh : g.d u = n
  induction n using Nat.strongRecOn generalizing u with
  | ind n ih =>
    have cert := (eight_checks c.member).1
    have check := cert u h
    simp only [Overlap.Table.test,Bool.and_eq_true] at check
    have last := check.2
    split at last
    · rename_i hd
      have root := beq_iff_eq.mp last
      rw [←root,←eh,hd,Nat.zero_mul]
      exact ⟨(Equivalent.refl _).cost,(Equivalent.refl _).cost⟩
    · rename_i hd
      simp only [Bool.and_eq_true,List.contains_iff_mem,decide_eq_true_eq] at last
      obtain ⟨⟨hp,adj⟩,dec⟩ := last
      have side := Overlap.Table.constant cert (.step h hp ((Overlap.Table.adj_iff cert h hp).mp adj))
      have eqroot : g.root u = g.root (g.prev u) := by unfold Overlap.Table.root; rw [side]
      have slots := c.both h hp
      have a := c.info h
      have parent := a.port c.coord c.reg c.rev c.lo c.hi (c.unique h) (a.parent hd)
      obtain ⟨fw,bw⟩ := (Port.iff parent (c.port hp) slots c.reg).mp
        ((a.parity (c.info hp) slots).mpr side)
      obtain ⟨x,y⟩ := ih (g.d (g.prev u)) (by omega) hp rfl
      rw [eqroot]
      have le := Nat.mul_le_mul_right (SmallSize.bound 7) (show g.d (g.prev u)+1 ≤ n by omega)
      rw [Nat.succ_mul] at le
      exact ⟨(fw.trans x).mono (by rw [Nat.add_comm]; exact le),(y.trans bw).mono le⟩

theorem join (h : u ∈ g.nodeList) (j : v ∈ g.nodeList) (path : Overlap.Chain g u v) :
    Cost (16 * SmallSize.bound 7) (model F p g rows u) (model F p g rows v) ∧
    Cost (16 * SmallSize.bound 7) (model F p g rows v) (model F p g rows u) := by
  have side := Overlap.Table.constant (eight_checks c.member).1 path
  have eqroot : g.root u = g.root v := by unfold Overlap.Table.root; rw [side]
  have a := c.to_root h
  rw [eqroot] at a
  have b := c.to_root j
  have le := Nat.mul_le_mul_right (SmallSize.bound 7)
    (Nat.add_le_add (c.info h).depth (c.info j).depth)
  rw [Nat.add_mul] at le
  exact ⟨(a.1.trans b.2).mono le,(b.1.trans a.2).mono (by rw [Nat.add_comm]; exact le)⟩
end Context
end Qwe.Rauzy.EightPairs.Panel
