import Qwe.PaperFour
import Qwe.NearUniform

/-! §14.1. In the reduction from Proposition 25 the only two negative
names persist. The order embedding shows they cannot be replaced by
other negative names or joined into a single chain. -/
namespace Qwe.Rauzy.Near
open Diagram Marked Select Promote Chains.Distribution
variable {s t : State} {i j : Nat} {f : Nat → Nat}

def OnlyBC (s : State) (i j : Nat) :=
  ∀ x, Mem s x → (Select.Neg s x ↔ x = i ∨ x = j)

/-- The two negative names in the contracted shape account for both
of the original negative names. An order embedding reflects signs. -/
theorem only_BC (two : PaperChord.TwoNegative t) (e : Emb s t f) (sh : Shape s i j) :
    OnlyBC s i j := by
  let l := (names t.1).filter (Negative.negative (forget t))
  have size : l.length = 2 := by
    unfold l
    rw [←List.countP_eq_length_filter]
    exact two.1
  have kept {x} (hx : Mem s x) (h : Select.Neg s x) : f x ∈ l :=
    List.mem_filter.mpr ⟨e.mem hx,(e.neg hx).mpr h⟩
  have a := kept sh.one.1.1 sh.minus
  have b := kept sh.two.1.1 sh.minus'
  intro x hx
  constructor
  · intro neg
    have c := kept hx neg
    by_cases xi : x = i
    · exact .inl xi
    by_cases xj : x = j
    · exact .inr xj
    have nd : [f x,f i,f j].Nodup := by
      have m : f x ≠ f i := fun eq => xi (e.inj _ _ eq)
      have n : f x ≠ f j := fun eq => xj (e.inj _ _ eq)
      have k : f i ≠ f j := fun eq => sh.ne (e.inj _ _ eq)
      simp [m,n,k]
    have le := nd.length_le_of_subset (l₂ := l) (by
      intro y hy
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
      rcases hy with rfl|rfl|rfl
      · exact c
      · exact a
      · exact b)
    simp [size] at le
  · rintro (rfl|rfl)
    · exact sh.minus
    · exact sh.minus'

/-- First assertion of Lemma 37 on any regular insertion of the
parallel pairs. The core is fixed in advance. -/
theorem lemma37_first {F : Frame} {m : Place} {M : Kit} {L : List Nat}
    (c : Cleared s) (two : PaperChord.TwoNegative s)
    (ds : Displays (M.insert (Cuts.core F) L) m s)
    (reg : Regular (M.insert (Cuts.core F) L)) (nd : L.Nodup) :
    ∃ t i j A, Proper t ∧ Clear t ∧ Shape t i j ∧ OnlyBC t i j ∧ Reduced t ∧
      (∃ m, Displays (Cuts.core F) m t) ∧ Fits t L A ∧
      Cost 1 s (Cuts.expand M t A) ∧ Cost 1 (Cuts.expand M t A) s := by
  obtain ⟨t,i,j,A,v,cl,sh,r,e,showing,fit,p,q⟩ := lemma37_reduce c ds reg nd
  exact ⟨t,i,j,A,v,cl,sh,only_BC two e sh,r,showing,fit,p,q⟩

/-- In slots 2 and 4 use the signs established at contraction.
On slots 1, 3 and 5 use the excluded triples and nonparallelism. -/
theorem clique_reduced (c : View s i j) (r : Reduced s) (two : OnlyBC s i j) :
    Clique s i j := by
  have slot {k x} (p : Slot s i j k x) (nz : k = 2 ∨ k = 4) :
      x = i ∨ x = j :=
    (two x p.1.1).mp ((c.rel p p).1.mpr nz)
  refine ⟨c.ord,?_,fun _ _ => c.singleton r (by unfold Middle; omega),?_,?_,
    fun _ _ _ _ p q lt => (c.reverse r p q lt).2.2⟩
  · intro x m
    have := band_bound s i j x
    have : band s i j x ≠ 6 := fun eq => c.no_end r ⟨m,eq⟩
    omega
  · intro x p
    rcases slot p (.inl rfl) with h|rfl
    · exact h
    have := p.2.symm.trans c.right.2
    omega
  · intro x p
    rcases slot p (.inr rfl) with rfl|h
    · have := p.2.symm.trans c.left.2
      omega
    exact h

end Qwe.Rauzy.Near
