import Qwe.FiveSix
import Qwe.PromoteEmb
import Qwe.FiniteInput
import Qwe.FiniteLift

/-! Replay the finite certificates of §10.3 with the actual names,
reference signs and gap labels. Clear endpoints are irreducible because
a prefix containing the lower head must reach the end of the upper row. -/
namespace Qwe.Rauzy.Promote
open Select Finite

variable {s : State} {p q : Local.Row} {d : Nat}

theorem clear_irred (v : Valid s) (ds : Distinct s) (h : Clear s) : Irred s := by
  intro k pos lt eq
  have len : k < (names s.1).length := by simpa [names] using lt
  have early : Y s ∈ (names s.1).take k := by
    apply eq.mem_iff.mpr
    obtain ⟨_,y,_,w,_,bot,_⟩ := ds
    change names s.2 = y::w at bot
    rw [Y,bot]
    cases k
    · contradiction
    · exact List.mem_cons_self
  obtain ⟨j,hj,head⟩ := List.mem_take_iff_getElem.mp early
  have le := h.1 _ (List.getElem_mem len)
  rw [U,U,←head,v.1.idxOf_getElem,v.1.idxOf_getElem] at le
  omega

private theorem normalized (v : Proper s) :
    ∃ p f, p.length = s.1.length ∧ Proper (state p) ∧
      Bare (state p) s ∧ Numbering s (state p) f := by
  obtain ⟨p,e⟩ := represent v.1
  obtain ⟨f,n⟩ := Numbering.of_bare v.1 e
  have len : p.length = s.1.length := by
    have le := Equivalent.length e
    rw [blank_state,Finite.size] at le
    simpa [blank] using le.symm
  exact ⟨p,f,len,⟨e.valid v.1,e.distinct v.2.1,e.irred v.2.2⟩,Equivalent.symm e,n⟩

private theorem replay {limit : Nat} {goal : State → Prop} (v : Proper s) (vp : Proper (state p))
    (rep : Bare (state p) s) (path : Local.Path p d q) (le : d ≤ limit)
    (clear : Clear (state q))
    (target : goal (state q))
    (preserve : ∀ {t : State} {f : Nat → Nat}, Emb (state q) t f →
      Proper (state q) → goal (state q) → goal t) :
    ∃ as t, Path s as t ∧ as.length ≤ limit ∧ Clear t ∧ goal t := by
  obtain ⟨as,t,actual,len,e⟩ := realize path vp.1 rep
  have back : Bare t (state q) := Equivalent.symm e
  have valid := back.valid (actual.valid v.1)
  have diff := back.distinct (actual.distinct v.2.1)
  have ok : Proper (state q) := ⟨valid,diff,clear_irred valid diff clear⟩
  obtain ⟨_,n⟩ := Numbering.of_bare valid e
  exact ⟨as,t,actual,by rwa [len],NumberedClear ok n clear,preserve (Emb.numbered n ok) ok target⟩

theorem case5 : Case5 := by
  intro s v n base arm
  obtain ⟨p,f,len,vp,rep,num⟩ := normalized v
  have emb := Emb.numbered num v
  obtain ⟨i,a⟩ := arm
  obtain ⟨_,_,path,le,c,b⟩ := five vp (len.trans n) (emb.base v base) ⟨f i,emb.arm v a⟩
  exact replay (goal := Base) v vp rep path le c b (fun e => e.base)

theorem case6 : Case6 := by
  intro s v n clear base full
  obtain ⟨p,_,len,vp,rep,num⟩ := normalized v
  have emb := Emb.numbered num v
  obtain ⟨_,_,path,le,c,b⟩ := six vp (len.trans n) (NumberedClear v num clear)
    (emb.base v base) (NumberedFull num v full)
  exact replay (goal := Five) v vp rep path le c b (fun e => e.five)

end Qwe.Rauzy.Promote
