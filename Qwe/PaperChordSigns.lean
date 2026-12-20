import Qwe.PaperChordDirection
import Qwe.NearOrder

namespace Qwe.Rauzy.PaperChord
open Select Promote Near Marked
variable {s : State} {i j e : Nat}

theorem directions (v : Proper s) (hi : 6 ≤ mu s) (far : Far s) (cl : Clear s)
    (p : Shape s i j) (m : Other s e) (a : e ≠ i) (b : e ≠ j) :
    Select.Neg s e ↔ ¬ ((U s i < U s e ∧ U s e < U s j) ↔
      (V s i < V s e ∧ V s e < V s j)) := by
  have eq : seen s.1 i j e = seen s.2 i j e := by
    obtain ⟨P,rfl,rfl,rfl⟩ := decompose v cl p
    have miss : e ∉ P.base := by
      have na : e ≠ P.A.name := m.2.1
      have nd : e ≠ P.D.name := m.2.2
      simp [Board.base,na,nd,a,b]
    have mem := (List.mem_append.mp (P.top_perm.mem_iff.mp m.1)).resolve_left miss
    obtain ⟨k,rfl⟩ := List.mem_iff_get.mp mem
    obtain ⟨D,chart⟩ := P.index v.1
    apply P.along v.1 chart k
    apply Bool.eq_false_iff.mpr
    exact fun bad => far ⟨_,v,P.seven v hi cl p chart k bad,
      (Equivalent.refl _).cost.mono (Nat.zero_le _)⟩
  change (signAt s.1 e != signAt s.2 e) = true ↔ _
  unfold seen at eq
  unfold U V
  grind
end Qwe.Rauzy.PaperChord
