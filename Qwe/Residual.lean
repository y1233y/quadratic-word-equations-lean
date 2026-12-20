import Qwe.PaperInterleave
import Qwe.RauzyBound
import Qwe.Parity
import Qwe.SmallSize
import Qwe.MatchingLinked

/-! What is needed from the rest of the geometric argument. The small
case only needs contraction for orders above ten. The seven-marked
connection is used only with the same parity and label sets. -/
namespace Qwe.Rauzy

def tagIndex : Signed.Row → Nat
  | [(.var i,_)] => i
  | _ => 0

theorem index_stable : Parity.Stable tagIndex := by
  intro g
  by_cases one : g.length = 1
  · obtain ⟨⟨x,b⟩,rfl⟩ := List.length_eq_one_iff.mp one
    cases x <;> rfl
  · have other (l : Signed.Row) (h : l.length ≠ 1) : tagIndex l = 0 := by
      match l with
      | [] => rfl
      | [_] => contradiction
      | (x,_)::_::_ => cases x <;> rfl
    rw [other _ (by simpa using one),other _ one]

theorem Start.unique {s : State} (h : Start s) : Parity.Unique tagIndex tagIndex s := by
  obtain ⟨_,r,v,rfl⟩ := h
  have aux (u : Row) (nd : (names u).Nodup) (b : Bool) :
      (Parity.tags tagIndex (u.map (labelCell b))).Nodup := by
    have eq : Parity.tags tagIndex (u.map (labelCell b)) = (names u).map (label b) := by
      simp [Parity.tags,names,Function.comp_def,labelCell,tagIndex]
    rw [eq]
    exact List.Pairwise.map _ (fun a c ne same => ne (by unfold label at same; omega)) nd
  exact ⟨aux _ v.1 _,aux _ (v.2.nodup v.1) _⟩

def parity (s : State) := Parity.I tagIndex tagIndex s

namespace Geometry

variable (G : Geometry)

def SmallRemaining (K : Nat) : Prop :=
  ∀ {s t : State} {as : List Act}, Valid s → Distinct s → Irred t → Path s as t →
    Labelled s → G.mu s ≤ 5 → 10 < s.1.length → Cost (K * s.1.length^2) s t

def Shared (root s t : State) : Prop :=
  ∃ F m n, Diagram.Regular F ∧ F.points.length = 2 * root.1.length ∧
    Diagram.Displays F m s ∧ Diagram.Displays F n t

def SameParity (K : Nat) : Prop :=
  ∀ {root s t : State}, Start root → 6 ≤ G.mu root → Proper s → Proper t →
    Linked root s → Linked s t → G.seven s → G.seven t →
    Parity.Unique tagIndex tagIndex s → Parity.Unique tagIndex tagIndex t →
    Parity.Transport tagIndex tagIndex s t → parity s = parity t → Shared root s t →
    Cost (K * root.1.length) s t

structure Obligations : Prop where
  small : ∃ K, G.SmallRemaining K
  entry : ∃ K, G.Entry K
  connect : ∃ K, G.SameParity K
  representatives : ∃ K, G.Representatives K
  noReturn : G.NoReturn

theorem discharge (a : G.Obligations) : G.Remaining := by
  obtain ⟨b,hb⟩ := small_size 10
  obtain ⟨k,hk⟩ := a.small
  obtain ⟨j,hj⟩ := a.connect
  refine ⟨⟨b+k,?_⟩,a.entry,⟨j,?_⟩,a.representatives,a.noReturn⟩
  · intro s t as v d i p lab small
    by_cases short : s.1.length ≤ 10
    · exact (hb v d i p short).mono (Nat.mul_le_mul_right _ (by omega))
    · exact (hk v d i p lab small (by omega)).mono (Nat.mul_le_mul_right _ (by omega))
  · intro root s t good high ps pt fromRoot link ms mt
    have nd := fromRoot.unique index_stable index_stable good.unique
    obtain ⟨F,reg,len,component⟩ := component_frame good.1.1 good.1.2.1
    obtain ⟨m,ms'⟩ := component s fromRoot
    obtain ⟨n,mt'⟩ := component t (fromRoot.trans link)
    exact hj good high ps pt fromRoot link ms mt nd (link.unique index_stable index_stable nd)
      (link.tags_perm index_stable index_stable) (link.interleaved index_stable index_stable nd)
      ⟨F,m,n,reg,len,ms',mt'⟩

end Geometry

theorem reduction {D : Nat} {G : Geometry} (dm : DayManea D) (g : G.Obligations) :
    (∃ C, Proposition11 C) ∧ (∃ K, Signed.ShortenOne K 13) ∧ (∃ L, CertificateBound L 15) := by
  obtain ⟨C,p⟩ := proposition11_of_geometry dm (G.discharge g)
  exact ⟨⟨C,p⟩,⟨_,Signed.shorten_of_proposition11 p⟩,certificates_of_proposition11 p⟩

end Qwe.Rauzy
