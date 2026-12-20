import Qwe.PromoteLift
import Qwe.ReversibleFive

/-! Clearing the tails by reversible exchanges. Both paths use the
same expansion table, so the lifted return has the original labelled pair
as its literal endpoint. -/
namespace Qwe.Rauzy.Promote
open Select

variable {s : State}

private theorem clear_one (v : Proper s) (b : Base s) (n : ¬ Clear s) :
    ∃ w, Travel 10 s w ∧ Travel (SmallSize.bound 5) w s ∧
      Proper w ∧ Base w ∧ tails w < tails s := by
  obtain ⟨t,⟨_,d,_,_,model⟩,vt,len,base,arm,nz⟩ := arm_projection v b n
  obtain ⟨u,as,bs,out,back,cl,bu,a,b⟩ := rev_five_short vt len base arm
  have big : Valid (expandState d t) := by rw [model.exactRows]; exact v.1
  obtain ⟨xs,p,e,_,l⟩ := model.lift v.1 out
  obtain ⟨ys,q,f,_,m⟩ := back.lift d (p.valid v.1)
  rw [model.exactRows] at q
  have vu : Proper u :=
    ⟨out.valid vt.1,out.distinct vt.2.1,back.irred (out.valid vt.1) vt.2.2⟩
  have vw : Proper (expandState d u) :=
    ⟨p.valid v.1,p.distinct v.2.1,q.irred (p.valid v.1) v.2.2⟩
  have decrease := tails_lift vt big out cl
  rw [model.exactRows] at decrease
  refine ⟨_,⟨xs,p,?_,Nat.le_trans l (Nat.mul_le_mul_right _ a)⟩,
    ⟨ys,q,?_,Nat.le_trans m (Nat.mul_le_mul_right _ b)⟩,vw,
    (Emb.expand vu vw.1).base vu bu,by omega⟩
  · rw [e]; exact Nat.le_trans (runs_le_length _) a
  · rw [f]; exact Nat.le_trans (runs_le_length _) b

private theorem budget (B : Nat) {i j : Nat} (lt : i < j) :
    B * i + B ≤ B * j := by
  rw [←Nat.mul_succ]
  exact Nat.mul_le_mul_left _ lt

theorem clear_round_trip {s : State} (v : Proper s) (b : Base s) :
    ∃ t, Travel (10 * tails s) s t ∧ Travel (SmallSize.bound 5 * tails s) t s ∧
      Proper t ∧ Clear t ∧ Base t := by
  by_cases c : Clear s
  · exact ⟨s,(Travel.refl _).mono (Nat.zero_le _),(Travel.refl _).mono (Nat.zero_le _),v,c,b⟩
  obtain ⟨w,first,last,vw,bw,lt⟩ := clear_one v b c
  obtain ⟨t,out,back,vt,ct,bt⟩ := clear_round_trip vw bw
  exact ⟨t,(first.trans out).mono (by rw [Nat.add_comm]; exact budget 10 lt),
    (back.trans last).mono (budget _ lt),vt,ct,bt⟩
termination_by tails s

theorem clear_both (v : Proper s) (b : Base s) :
    ∃ t as bs, Path s as t ∧ Path t bs s ∧ Proper t ∧ Clear t ∧ Base t ∧
      runs as ≤ SmallSize.bound 5 * tails s ∧ runs bs ≤ SmallSize.bound 5 * tails s := by
  obtain ⟨t,⟨as,p,a,_⟩,⟨bs,q,c,_⟩,vt,ct,bt⟩ := clear_round_trip v b
  exact ⟨t,as,bs,p,q,vt,ct,bt,Nat.le_trans a (Nat.mul_le_mul_right _ (by decide)),c⟩

end Qwe.Rauzy.Promote
