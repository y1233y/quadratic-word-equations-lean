import Qwe.PaperProjectionLap
import Qwe.PaperSevenExchange
import Qwe.SevenInduction

/-! §§8.2 and 9. Begin with a seven-name projection, restore a pair
from just one tail at each step, and use the eight-name exchange
until both root neighbours are retained. -/
namespace Qwe.Rauzy.Seven.Tail
open Promote Parity

variable {s t : State} {l r : Tag} {K : Nat}

/-- Normalize the P-projection inside a seven-name base. The final
gap of each row of the base is unchanged. -/
theorem enter (v : Proper s) (o : Opened s) :
    ∃ t, Proper t ∧ Core t ∧ LiftBound (SmallSize.bound 7) s t ∧
      LiftBound (SmallSize.bound 7) t s ∧ s.1.length = t.1.length := by
  obtain ⟨w,d,q,_,_,_,rfl⟩ := o
  obtain ⟨a,_,_,go,back,qa,ca,_,_⟩ := within_Q q
  obtain ⟨_,first,_,_,_⟩ := go.lift d v.1
  have big := first.valid v.1
  obtain ⟨_,last,_,_,_⟩ := back.lift d big
  exact ⟨_,⟨big,first.distinct v.2.1,last.irred big v.2.2⟩,
    ⟨_,qa,ca,Emb.expand qa.1 big⟩,
    (LiftBound.small q.1.1 (Nat.le_of_eq q.2.1) (Cost.of_path go)).expand q.1.1 v.1 big,
    (LiftBound.small qa.1.1 (Nat.le_of_eq qa.2.1) (Cost.of_path back)).expand qa.1.1 big v.1,first.length⟩

private theorem add_one {i j : Nat} (lt : i < j) : price * i + price ≤ price * j := by
  rw [←Nat.mul_succ]
  exact Nat.mul_le_mul_left _ lt

/-- At most one eight-name exchange per traversal of either tail.
The return trip goes through the same choices in reverse. -/
theorem clear {s : State} (v : Proper s) (b : Core s) :
    ∃ t, Proper t ∧ ClearBase t ∧ LiftBound (price * tails s) s t ∧
      LiftBound (price * tails s) t s := by
  by_cases c : Clear s
  · obtain ⟨_,q,_,a⟩ := b
    obtain ⟨_,pr,qr,_⟩ := recover_Q v c q a
    have stay := (LiftBound.zero (Equivalent.refl s)).mono (Nat.zero_le (price * tails s))
    exact ⟨s,v,⟨c,_,pr,qr⟩,stay,stay⟩
  obtain ⟨u,vu,bu,lt,go,back⟩ := decrease v b c
  obtain ⟨t,vt,bt,out,ret⟩ := clear vu bu
  exact ⟨_,vt,bt,(go.trans out).mono (by rw [Nat.add_comm]; exact add_one lt),
    (ret.trans back).mono (add_one lt)⟩
termination_by tails s

def preparation := SmallSize.bound 7 * 2 + price * 2

private theorem bound {n m : Nat} (pos : 1 ≤ n) (le : m ≤ 2*n) :
    SmallSize.bound 7 + (SmallSize.bound 7 + price * m) ≤ preparation * n := by
  rw [preparation,Nat.add_mul,Nat.mul_assoc price,←Nat.add_assoc,←Nat.mul_two]
  exact Nat.add_le_add (Nat.le_mul_of_pos_right _ pos) (Nat.mul_le_mul_left _ le)

/-- The seven-name clearing argument of §8.2, starting directly from
the definition of a seven-marked state. -/
theorem prepare (v : Proper s) (h : Marked.seven s) :
    ∃ t, Proper t ∧ ClearBase t ∧ LiftBound (preparation * s.1.length) s t ∧
      LiftBound (preparation * s.1.length) t s := by
  have size := size_lower h
  obtain ⟨z,u,_,_,_,⟨_,d,_,_,model⟩,n,p,qu,ret,eq⟩ := h
  have labels := slots_path p model.slots
  have uniq := p.unique slot_stable slot_stable model.unique_slots
  obtain ⟨vu,first,last⟩ := Paper.projection_moves model v (Nat.le_of_eq n) p ret eq
  have o : Opened (expandState d u) := ⟨u,d,qu,labels.1,labels.2,uniq,rfl⟩
  have sizeEq : s.1.length = (expandState d u).1.length := by
    obtain ⟨_,_,path,e,_⟩ := first.cost v.1
    exact path.length.trans e.length
  obtain ⟨w,vw,bw,go,back,len⟩ := enter vu o
  obtain ⟨t,vt,bt,out,returning⟩ := clear vw bw
  have cap := tails_bound vw
  rw [←len,←sizeEq] at cap
  have total := bound (by omega : 1 ≤ s.1.length) cap
  refine ⟨_,vt,bt,(first.trans (go.trans out)).mono total,?_⟩
  exact ((returning.trans back).trans last).mono
    (by rw [Nat.add_comm _ (SmallSize.bound 7),Nat.add_comm (price * _)]; exact total)

def scale (K : Nat) := preparation + (SmallSize.bound 7 + 2*K) + preparation

private theorem estimate {n : Nat} (h : 1 ≤ n) :
    preparation*n + budget K n + preparation*n ≤ scale K * n := by
  rw [scale,Nat.add_mul,Nat.add_mul,Nat.add_mul]
  have a := Nat.le_mul_of_pos_right (SmallSize.bound 7) h
  have b := Nat.mul_le_mul_left (2*K) (Nat.sub_le n 7)
  exact Nat.add_le_add (Nat.add_le_add (Nat.le_refl _) (Nat.add_le_add a b)) (Nat.le_refl _)

/-- Apply the common-deletion induction to the resulting cleared bases. -/
theorem link (del : Deletion K) (c : PairOn l r s t)
    (eq : I l r s = I l r t) (x : Marked.seven s) (y : Marked.seven t) :
    LiftBound (scale K * s.1.length) s t := by
  obtain ⟨u,vu,bu,left,_⟩ := prepare c.first x
  obtain ⟨w,vw,bw,right,back⟩ := prepare c.second y
  have p := left.cost c.first.1
  have q := right.cost c.second.1
  have join := contract del (c.follow vu vw p q) (c.agree eq p q) bu bw
  have len : s.1.length = u.1.length := by
    obtain ⟨_,_,p,e,_⟩ := p
    exact p.length.trans e.length
  rw [←len] at join
  rw [←c.same_size] at back
  have lo := size_lower x
  exact ((left.trans join).trans back).mono (estimate (by omega))

end Qwe.Rauzy.Seven.Tail
