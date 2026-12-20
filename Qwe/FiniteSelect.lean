import Qwe.FiniteEntry

/-! The witness to local selection can be described by deleting
letters directly in the two rows. No choice of expansion is needed. -/
namespace Qwe.Rauzy.Finite

variable {s t : State}

def Test (s : State) :=
  Irred s ∧ s.1.length ≤ 6 ∧ (¬conditionA s ∨ Extra s)

def Filtered (s : State) :=
  ∃ k, Plus.Ready k s.1 ∧ Plus.Ready k s.2 ∧ Test (restrictTo k s)

theorem Test.bare (h : Test s) (v : Valid s) (e : Bare s t) : Test t := by
  have back : Bare t s := Equivalent.symm e
  have len : t.1.length = s.1.length := by simpa [blank] using Equivalent.length back
  refine ⟨e.irred h.1,len ▸ h.2.1,?_⟩
  rcases h.2.2 with fail | ⟨p,eq,x⟩
  · exact .inl fun a => fail (back.condition (e.valid v) a)
  · exact .inr ⟨p,Equivalent.trans eq e,x⟩

theorem filtered_iff (v : Valid s) (ds : Distinct s) : Filtered s ↔ SmallProjection s := by
  constructor
  · rintro ⟨k,a,b,h⟩
    obtain ⟨t,d,m⟩ := Projection.project k v ds a b
    have e : Bare (restrictTo k s) t := by
      rw [Bare,m.blank_restrict]
      exact .refl _
    have back : Bare t (restrictTo k s) := Equivalent.symm e
    exact ⟨t,⟨k,d,a,b,m⟩,h.bare (back.valid m.valid) e⟩
  · rintro ⟨t,⟨k,d,a,b,m⟩,h⟩
    have e : Bare t (restrictTo k s) := by
      rw [Bare,m.blank_restrict]
      exact .refl _
    exact ⟨k,a,b,Test.bare h m.valid e⟩

theorem from_filter (v : Proper s) (neg : BothNegative s) (k : Nat → Bool)
    (a : Plus.Ready k s.1) (b : Plus.Ready k s.2) (i : Irred (restrictTo k s))
    (hi : (restrictTo k s).1.length ≤ 6)
    (test : ¬conditionA (restrictTo k s) ∨ Extra (restrictTo k s)) : Found s 14 :=
  to_four v neg ((filtered_iff v.1 v.2.1).mp ⟨k,a,b,i,hi,test⟩)

end Qwe.Rauzy.Finite
