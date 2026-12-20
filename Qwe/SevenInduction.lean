import Qwe.SevenPrepare
import Qwe.SevenMoves

/-! §9. The induction uses a simultaneous choice of pairs to
delete, at bounded cost on each side. Count the projected moves and compose
the common expansions before lifting each such move. -/
namespace Qwe.Rauzy.Seven
open Parity
variable {l r : Tag} {s t : State} {K : Nat}

/-- A common smaller diagram after exchanges. The same table restores
the removed pairs. The number of names may drop by more than one. -/
def Smaller (K : Nat) (s t : State) : Prop :=
  ∃ u v d a b, u.1.length < s.1.length ∧ ClearBase u ∧ ClearBase v ∧
    Reduction d a b u v ∧ Proper (expandState d u) ∧ Proper (expandState d v) ∧
    LiftBound K s (expandState d u) ∧ LiftBound K t (expandState d v) ∧ LiftBound K (expandState d v) t

/-- If a short root is joined to a second cycle, record the next
deletion on the resulting long root immediately, unless n is now 7. -/
inductive Progress (K : Nat) (s t : State) : Prop
  | single : Smaller K s t → Progress K s t
  | joined {u v : State} {d a b} : u.1.length < s.1.length → ClearBase u → ClearBase v →
      Reduction d a b u v → Proper (expandState d u) → Proper (expandState d v) →
      LiftBound K s (expandState d u) → LiftBound K t (expandState d v) → LiftBound K (expandState d v) t →
      Smaller K u v → Progress K s t

/-- The local step proved in SevenComplete. It does not ask for a path from
s to t, only local exchanges followed by a common deletion. -/
def Deletion (K : Nat) : Prop := ∀ {s t : State} {l r : Tag},
  PairOn l r s t → I l r s = I l r t → ClearBase s → ClearBase t →
    7 < s.1.length → Progress K s t

def budget (K n : Nat) := SmallSize.bound 7 + 2 * K * (n - 7)

private theorem next {i j : Nat} (lo : 7 ≤ i) (lt : i < j) :
    K + budget K i + K ≤ budget K j := by
  have ineq := Nat.mul_le_mul_left (2*K) (show i-7+1 ≤ j-7 by omega)
  rw [Nat.mul_succ] at ineq
  unfold budget
  omega

private theorem lift_stage {u v : State} {d : Expansion} {a b : Tag}
    (c : PairOn l r s t) (eq : I l r s = I l r t)
    (lt : u.1.length < s.1.length) (pu : ClearBase u) (pv : ClearBase v)
    (red : Reduction d a b u v) (vu : Proper (expandState d u)) (vv : Proper (expandState d v))
    (left : LiftBound K s (expandState d u)) (right : LiftBound K t (expandState d v))
    (back : LiftBound K (expandState d v) t)
    (ih : PairOn a b u v → I a b u = I a b v → ClearBase u → ClearBase v →
      LiftBound (budget K u.1.length) u v) : LiftBound (budget K s.1.length) s t := by
  have p := left.cost c.first.1
  have q := right.cost c.second.1
  have agree := red.parity (c.follow vu vv p q) (c.agree eq p q)
  have inner := ih red.pair agree pu pv
  have up := inner.expand red.pair.first.1 vu.1 vv.1
  exact ((left.trans up).trans back).mono (next (size_lower pu.marked) lt)

theorem contract {l r : Tag} {s t : State} (del : Deletion K)
    (c : PairOn l r s t) (eq : I l r s = I l r t) (x : ClearBase s) (y : ClearBase t) :
    LiftBound (budget K s.1.length) s t := by
  by_cases le : s.1.length ≤ 7
  · have h := x.marked
    have low := size_lower h
    exact (LiftBound.small c.first.1 le (on_seven c eq (by omega) h y.marked)).mono (Nat.le_add_right ..)
  cases del c eq x y (Nat.lt_of_not_le le) with
  | single short =>
    obtain ⟨u,v,d,a,b,lt,pu,pv,red,vu,vv,left,right,back⟩ := short
    exact lift_stage c eq lt pu pv red vu vv left right back (fun c' e a b =>
      contract del c' e a b)
  | joined lt pu pv red vu vv left right back second =>
    apply lift_stage c eq lt pu pv red vu vv left right back
    intro c' e _ _
    obtain ⟨u,v,d,a,b,lt',xu,xv,red',wu,wv,p,q,r⟩ := second
    exact lift_stage c' e lt' xu xv red' wu wv p q r (fun c'' e' a b =>
      contract del c'' e' a b)
termination_by s.1.length
decreasing_by all_goals omega

def scale (K : Nat) := prepCost + (SmallSize.bound 7 + 2*K) + prepCost

private theorem estimate {n : Nat} (h : 1 ≤ n) :
    prepCost*n + budget K n + prepCost*n ≤ scale K * n := by
  rw [scale,Nat.add_mul,Nat.add_mul,Nat.add_mul]
  have a := Nat.le_mul_of_pos_right (SmallSize.bound 7) h
  have b := Nat.mul_le_mul_left (2*K) (Nat.sub_le n 7)
  exact Nat.add_le_add (Nat.add_le_add (Nat.le_refl _) (Nat.add_le_add a b)) (Nat.le_refl _)

theorem link_of_exchanges (six : Exchange6) (del : Deletion K)
    (c : PairOn l r s t) (eq : I l r s = I l r t) (x : Marked.seven s) (y : Marked.seven t) :
    Cost (scale K * s.1.length) s t := by
  obtain ⟨u,_,_,p,_,vu,pu,le,_⟩ := prepare_from_six six c.first x
  obtain ⟨v,_,_,q,ret,vv,pv,_,rb⟩ := prepare_from_six six c.second y
  have left := (Cost.of_path p).mono le
  have right := Cost.of_path q
  have join := contract del (c.follow vu vv left right) (c.agree eq left right)
    (pu.base vu) (pv.base vv)
  rw [←p.length] at join
  rw [←c.same_size] at rb
  have lo := size_lower x
  exact ((left.trans (join.cost vu.1)).trans ((Cost.of_path ret).mono rb)).mono (estimate (by omega))

end Qwe.Rauzy.Seven
