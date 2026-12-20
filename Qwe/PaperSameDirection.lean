import Qwe.PromoteEmb

/-! Directions on P(N) from the three intervals in each row. -/
namespace Qwe.Rauzy.PaperChord
open Select Promote
variable {s : State}

/-- The two signs agree after reversing the intervening blocks
and the reference direction of the upper traversal. -/
def Same (s : State) (i j e : Nat) : Prop :=
  Select.Neg s e ↔ ((U s i < U s e ∧ U s e < U s j) ↔
    (V s i < V s e ∧ V s e < V s j))

instance (s : State) (i j e : Nat) : Decidable (Same s i j e) := by
  unfold Same Select.Neg
  infer_instance

def Twisted (s : State) :=
  ∃ i j e, Shape s i j ∧ Other s e ∧ e ≠ i ∧ e ≠ j ∧ Same s i j e

theorem Twisted.embed {t : State} {f : Nat → Nat} (h : Twisted s)
    (v : Proper s) (a : Emb s t f) : Twisted t := by
  obtain ⟨i,j,e,p,o,ni,nj,same⟩ := h
  refine ⟨_,_,_,a.shape v p,a.other o,fun h => ni (a.inj _ _ h),
    fun h => nj (a.inj _ _ h),?_⟩
  rw [Same,a.neg o.1,a.u p.one.1.1 o.1,a.u o.1 p.two.1.1,
    a.v p.one.1.1 o.1,a.v o.1 p.two.1.1]
  exact same

end Qwe.Rauzy.PaperChord
