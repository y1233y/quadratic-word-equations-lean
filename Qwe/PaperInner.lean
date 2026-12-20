import Qwe.PaperSameDirection

/-! §11.1. The same-direction chord is internal to both rows. -/
namespace Qwe.Rauzy.PaperChord
open Select Promote
variable {s t : State} {f : Nat → Nat}

def Inner (s : State) :=
  ∃ i j e, Shape s i j ∧ Both s e ∧ e ≠ i ∧ e ≠ j ∧ Same s i j e

theorem Inner.embed (h : Inner s) (v : Proper s) (a : Emb s t f) : Inner t := by
  obtain ⟨i,j,e,p,o,ni,nj,same⟩ := h
  refine ⟨_,_,_,a.shape v p,a.both v o,fun h => ni (a.inj _ _ h),
    fun h => nj (a.inj _ _ h),?_⟩
  rw [Same,a.neg o.1.1,a.u p.one.1.1 o.1.1,a.u o.1.1 p.two.1.1,
    a.v p.one.1.1 o.1.1,a.v o.1.1 p.two.1.1]
  exact same

end Qwe.Rauzy.PaperChord
