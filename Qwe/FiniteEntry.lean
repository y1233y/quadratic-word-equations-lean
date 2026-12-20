import Qwe.SelectSmall
import Qwe.FiniteHeads

/-! §10 and Appendix A.3. A suitable small projection suffices for an
actual directed path of at most 14 runs to a four-marked state. -/
namespace Qwe.Rauzy.Finite

variable {s t : State} {n m : Nat}

/-- Clauses 2–4 use exactly the normalized comparison tests from
Appendix A.3. Clause 1 uses the full signed condition A. -/
def Extra (t : State) : Prop :=
  ∃ p, Bare (state p) t ∧ Entry.extraCases p = true

def SmallProjection (s : State) : Prop :=
  ∃ t, Marked.Projects s t ∧ Irred t ∧ t.1.length ≤ 6 ∧ (¬conditionA t ∨ Extra t)

theorem below_four (v : Proper t) (neg : BothNegative t) (small : t.1.length ≤ 3) :
    conditionA t := by
  exact Select.small_assignment v neg small

theorem Found.mono (f : Found s n) (le : n ≤ m) : Found s m := by
  obtain ⟨bs,w,path,a,b,ok⟩ := f
  exact ⟨bs,w,path,Nat.le_trans a le,Nat.le_trans b (Nat.mul_le_mul_right _ le),ok⟩

private theorem applicable (v : Proper t) (neg : BothNegative t)
    (test : ¬conditionA t ∨ Extra t) :
    4 ≤ t.1.length ∧ ∃ p, Bare (state p) t ∧
      (¬Entry.ConditionA p ∨ Entry.extraCases p = true) := by
  rcases test with fail | ⟨p,e,extra⟩
  · have lo : 4 ≤ t.1.length := by
      apply Classical.byContradiction
      exact fun h => fail (below_four v neg (by omega))
    obtain ⟨p,e,hp,_⟩ := input v neg
    have len : p.length = t.1.length := by simpa [Local.indices] using hp.length_eq
    exact ⟨lo,p,e,.inl fun h => fail (e.condition (valid hp) (condition (valid hp) (by omega) h))⟩
  · have len : p.length = t.1.length := by simpa [blank] using Equivalent.length e
    refine ⟨?_,p,e,.inr extra⟩
    apply Classical.byContradiction
    intro h
    have small : p.length ≠ 4 ∧ p.length ≠ 5 := by omega
    simp [Entry.extraCases,small.1,small.2] at extra

theorem from_projection (v : Proper s) (neg : BothNegative s) (hit : SmallProjection s) :
    ∃ n, 4 ≤ n ∧ n ≤ 6 ∧ Found s (Entry.cap n) := by
  obtain ⟨t,proj,it,hi,test⟩ := hit
  have vt : Proper t := by
    obtain ⟨_,_,_,_,model⟩ := proj
    exact ⟨model.valid,model.distinct,it⟩
  have both := projected_negative v.1 neg proj
  obtain ⟨lo,p,e,applyTest⟩ := applicable vt both test
  obtain ⟨hp,hb,ht,ir⟩ := check_input vt both e
  exact ⟨_,lo,hi,entry_lift v proj lo hi hp hb ht ir applyTest e⟩

/-- Full-size conclusion of the finite check, including hidden
variables, directions of gap words and both original heads. -/
theorem to_four (v : Proper s) (neg : BothNegative s) (hit : SmallProjection s) :
    Found s 14 := by
  obtain ⟨n,_,hi,f⟩ := from_projection v neg hit
  exact f.mono (by unfold Entry.cap; omega)

/-- On at most six names no separate projection hypothesis is needed. -/
theorem small_source (v : Proper s) (neg : BothNegative s) (hi : s.1.length ≤ 6)
    (fail : ¬conditionA s) :
    ∃ as w, Path s as w ∧ as.length ≤ Entry.cap s.1.length ∧
      Proper w ∧ VisibleP w ∧ Marked.four w := by
  obtain ⟨lo,p,e,h⟩ := applicable v neg (.inl fail)
  obtain ⟨hp,hb,ht,ir⟩ := check_input v neg e
  obtain ⟨as,w,path,le,i,vis⟩ := entry_normalized lo hi hp hb ht ir h e
  have vw := path.valid v.1
  have dw := path.distinct v.2.1
  exact ⟨as,w,path,le,⟨vw,dw,i⟩,vis,vis.four vw dw⟩

end Qwe.Rauzy.Finite
