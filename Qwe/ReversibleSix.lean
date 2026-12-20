import Qwe.FiveChoice
import Qwe.TailSix
import Qwe.ReversibleSixData

/-! Six-letter reversible clearance with an internal full five-name minor.
After replay, the normalized return is closed on the original names, signs
and gap labels by a power of the loop and a bounded path shortening. -/
namespace Qwe.Rauzy.Promote
open Select Finite

theorem Check.six_round {p : Local.Row} (v : Proper (state p)) (n : p.length = 6)
    (h : Internal (state p)) (a : ∃ w, Arm (state p) w) : Check.SixLoop p :=
  Check.verify_six_rounds Check.rev_six_audit.1 p
    (Check.rev_cover v n h a (tail6 v n h a))

variable {s : State}

theorem rev_six_short (v : Proper s) (n : s.1.length = 6) (b : Internal s)
    (a : ∃ i, Arm s i) :
    ∃ t as bs, Path s as t ∧ Path t bs s ∧ Clear t ∧ Five t ∧
      as.length ≤ 14 ∧ bs.length ≤ SmallSize.bound 6 := by
  obtain ⟨p,rep⟩ := represent v.1
  obtain ⟨f,num⟩ := Numbering.of_bare v.1 rep
  have len : p.length = 6 := by
    have e := Equivalent.length rep
    rw [blank_state,Finite.size] at e
    simpa [blank,n] using e.symm
  have vp : Proper (state p) := ⟨rep.valid v.1,rep.distinct v.2.1,rep.irred v.2.2⟩
  have emb := Emb.numbered num v
  obtain ⟨i,arm⟩ := a
  obtain ⟨q,k,d,out,back,clear,base,le,_⟩ := Check.six_round vp len
    (emb.internal v b) ⟨f i,emb.arm v arm⟩
  obtain ⟨as,t,pth,l,eq⟩ := realize out vp.1 (s := s) (Equivalent.symm rep)
  have rev : Bare t (state q) := Equivalent.symm eq
  have vt := pth.valid v.1
  have valid := rev.valid vt
  have diff := rev.distinct (pth.distinct v.2.1)
  have vq : Proper (state q) := ⟨valid,diff,clear_irred valid diff clear⟩
  obtain ⟨_,num'⟩ := Numbering.of_bare valid eq
  obtain ⟨rs,u,ret,_,same⟩ := realize back valid eq
  have bare : Bare s u := Equivalent.trans rep same
  obtain ⟨_,_,_,_,close,_,_⟩ := (pth.append ret).round_trip v.1 bare
  obtain ⟨bs,path,cap⟩ := SmallSize.shorten vt (ret.append close)
  rw [←pth.length,n] at cap
  exact ⟨t,as,bs,pth,path,NumberedClear vq num' clear,
    (Emb.numbered num' vq).five vq base,by rwa [l],cap⟩

theorem rev_six (v : Proper s) (n : s.1.length = 6) (b : Internal s) (a : ∃ i, Arm s i) :
    ∃ t as bs, Path s as t ∧ Path t bs s ∧ Clear t ∧ Five t ∧
      as.length ≤ SmallSize.bound 6 ∧ bs.length ≤ SmallSize.bound 6 := by
  obtain ⟨t,as,bs,p,q,c,h,l,r⟩ := rev_six_short v n b a
  exact ⟨_,_,_,p,q,c,h,Nat.le_trans l (by decide),r⟩

end Qwe.Rauzy.Promote
