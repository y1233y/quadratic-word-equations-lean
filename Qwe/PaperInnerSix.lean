import Qwe.PaperLiteral
import Qwe.PaperInnerVerify
import Qwe.PaperTailSixVerify
import Qwe.PaperRound
import Qwe.PromoteFinite
import Qwe.SmallSize
import Qwe.FiniteLift

/-! §11.1. Use the reversible six-name clearance supplied by the
five-name exchanges in the tables of Appendix A.2. -/
namespace Qwe.Rauzy.PaperChord
open Select Finite Promote
variable {s : State}

private theorem on_arm (v : Proper s) (n : s.1.length = 6) (b : Twisted s)
    (a : ∃ i, Arm s i) :
    ∃ t as bs, Path s as t ∧ Path t bs s ∧ Clear t ∧ Twisted t ∧
      as.length ≤ SmallSize.bound 6 ∧ bs.length ≤ SmallSize.bound 6 := by
  obtain ⟨p,rep⟩ := represent v.1
  obtain ⟨f,num⟩ := Numbering.of_bare v.1 rep
  have len : p.length = 6 := by
    have e := Equivalent.length rep
    rw [blank_state,Finite.size] at e
    simpa [blank,n] using e.symm
  have vp : Proper (state p) := ⟨rep.valid v.1,rep.distinct v.2.1,rep.irred v.2.2⟩
  have emb := Emb.numbered num v
  obtain ⟨i,arm⟩ := a
  have internal := b.embed v emb
  have side : ∃ i, Arm (state p) i := ⟨f i,emb.arm v arm⟩
  have checked : PaperSix.Lifted p ∧ Inner.Loop p := by
    by_cases inner : Inner (state p)
    · exact Inner.checked p (Inner.cover vp len inner side)
    · exact TailSix.checked p (TailSix.cover vp len internal side inner)
  obtain ⟨q,k,d,out,back,clear,base⟩ := checked.2
  obtain ⟨_,t,pth,_,eq⟩ := realize out vp.1 (s := s) (Equivalent.symm rep)
  have rev : Bare t (state q) := Equivalent.symm eq
  have vt := pth.valid v.1
  have valid := rev.valid vt
  have diff := rev.distinct (pth.distinct v.2.1)
  have vq : Proper (state q) := ⟨valid,diff,clear_irred valid diff clear⟩
  obtain ⟨_,num'⟩ := Numbering.of_bare valid eq
  obtain ⟨rs,u,ret,_,same⟩ := realize back valid eq
  have bare : Bare s u := Equivalent.trans rep same
  -- The lifted loop already restores the gaps by §6.2.
  obtain ⟨_,_,z,reps,eqz⟩ := Paper.round (pth.append ret) v bare
  obtain ⟨_,suffix,_,_⟩ := reps.realise
  -- Exchange6 asks for literal names as well as the original gaps.
  obtain ⟨_,fix⟩ := Paper.literal_of_equiv ((pth.append ret).append suffix) v.1 eqz.symm
  have close := suffix.append fix
  obtain ⟨bs,path,cap⟩ := SmallSize.shorten vt (ret.append close)
  rw [←pth.length,n] at cap
  obtain ⟨_,short,le⟩ := SmallSize.shorten v.1 pth
  rw [n] at le
  exact ⟨t,_,bs,short,path,NumberedClear vq num' clear,
    base.embed vq (Emb.numbered num' vq),le,cap⟩

/-- §11.1 and Appendix A.2. No assumption that the same-direction
pair is internal. If the tails are empty there is nothing to do. -/
theorem trip (v : Proper s) (n : s.1.length = 6) (b : Twisted s) :
    ∃ t as bs, Path s as t ∧ Path t bs s ∧ Clear t ∧ Twisted t ∧
      as.length ≤ SmallSize.bound 6 ∧ bs.length ≤ SmallSize.bound 6 := by
  by_cases clear : Clear s
  · exact ⟨s,[],[],.nil _,.nil _,clear,b,Nat.zero_le _,Nat.zero_le _⟩
  exact on_arm v n b (arm_of_not_clear v clear)

end Qwe.Rauzy.PaperChord
