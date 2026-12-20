import Qwe.PaperReduced

/-! §14.2. A same-side chord would contain a minimal one. Its two
consecutive visits in the opposite orders give parallel edges. -/
namespace Qwe.Rauzy.PaperChord
open Marked Near Promote Select Innermost
variable {s : State} {i j : Nat}

theorem no_trip (v : Proper s) (far : Far s) : ¬ ToSeven s := by
  rintro ⟨w,_,_,_,ret,ok,seven,_,le⟩
  refine far ⟨w,ok,seven,(Cost.of_path ret).mono (Nat.le_trans le ?_)⟩
  exact Nat.le_trans (by unfold fiveCost; omega) (Nat.le_mul_of_pos_right _ (positive v))

theorem opposite_sides (v : Proper s) (hi : 6 ≤ mu s) (far : Far s)
    (cl : Clear s) (p : Shape s i j) (r : Reduced s) : OnlyBC s i j := by
  have ctx : Innermost.Context s :=
    ⟨v,hi,fun z => far ⟨s,v,z,((Equivalent.refl _).cost.mono (Nat.zero_le _))⟩,
      no_trip v far,cl,⟨i,j,p⟩⟩
  have no {a z} (m : Minus s a) (n : Minus s z) (adj : Adjacent s a z) : False := by
    rcases adj with ⟨up,dn⟩|⟨up,dn⟩
    · exact r.1 a z ⟨m.1,n.1,up,.inr ⟨m.2,n.2,dn⟩⟩
    · exact r.1 z a ⟨n.1,m.1,up,.inr ⟨n.2,m.2,dn⟩⟩
  intro e he
  constructor
  · intro neg
    by_cases a : e = i
    · exact .inl a
    by_cases b : e = j
    · exact .inr b
    have other : Other s e := ⟨he,fun h => p.first (h ▸ neg),fun h => p.second (h ▸ neg)⟩
    obtain ⟨_,m,_,_,left|right⟩ := Innermost.choose ctx p ⟨other,neg⟩ a b
    · exact False.elim (no ⟨p.one.1,p.minus⟩ m left)
    · exact False.elim (no ⟨p.two.1,p.minus'⟩ m right)
  · rintro (rfl|rfl)
    · exact p.minus
    · exact p.minus'

end Qwe.Rauzy.PaperChord
