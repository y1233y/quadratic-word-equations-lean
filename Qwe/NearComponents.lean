import Qwe.NearOutside

/-! In the marked normal form the common start and the finishing
point of Z are distinct points off the root cycle. -/
namespace Qwe.Rauzy.Near
open Diagram Marked
variable {F : Frame} {m : Place} {s : State} {u : Row} {x y : Point}

theorem normal_support (h : blank s = normal true u) (d : Displays F m s) (r : Regular F) :
    ∃ l, (F.root :: m 0 true :: m 1 false :: m 1 true ::
      (l ++ [m 4 false,m 4 true])).Perm F.points := by
  have ne : s.1 ≠ [] := by
    have k := congrArg Prod.fst h
    intro e; simp [blank,e,normal] at k
  have aux := (d.aux_perfect r false ne).support
  change ((auxiliary m F.root s.1).map Prod.fst).Perm F.points at aux
  have front_eq : Diagram.front m F.root s.1 = m 0 true := by
    have k : Diagram.front m F.root s.1 = Diagram.front m F.root (s.1.map blankCell) := by cases s.1 <;> rfl
    rw [k,show s.1.map blankCell = _ from congrArg Prod.fst h]
    rfl
  have tail_eq : names s.1.tail = 1::(names (B₀ :: (u ++ [C₀])) ++ [4]) := by
    have k : names s.1.tail = names (s.1.map blankCell).tail := by
      cases s.1 <;> simp [names,List.map_map,Function.comp_def,blankCell]
    rw [k,show s.1.map blankCell = _ from congrArg Prod.fst h]
    simp [names,normal,Z,D]
  rw [auxiliary,front_eq,pairs,tail_eq,List.flatMap_cons,List.flatMap_append,
    List.map_append,List.map_append,List.map_append] at aux
  exact ⟨(pairs m (B₀ :: (u ++ [C₀]))).map Prod.fst,aux⟩

theorem normal_free (h : blank s = normal true u) (d : Displays F m s) (r : Regular F) :
    let q := initial m F.root s.1
    q ∈ F.points ∧ pin m true ∈ F.points ∧ q ≠ pin m true ∧
      ¬Connected F F.root q ∧ ¬Connected F F.root (pin m true) := by
  obtain ⟨l,perm⟩ := normal_support h d r
  have nd := perm.symm.nodup r.top
  have e := (normal_start h m F.root).2
  have k := d.meet.trans e
  dsimp only
  rw [k]
  change m 4 false ∈ F.points ∧ m 1 true ∈ F.points ∧ m 4 false ≠ m 1 true ∧
      ¬Connected F F.root (m 4 false) ∧ ¬Connected F F.root (m 1 true)
  have no (x : Point) (n : x ∉ rootFour F m) : ¬Connected F F.root x :=
    fun p => n ((normal_root h d r p).mp List.mem_cons_self)
  refine ⟨perm.mem_iff.mp (by simp),perm.mem_iff.mp (by simp),?_,no _ ?_,no _ ?_⟩ <;>
    simp [rootFour,List.nodup_append] at nd ⊢ <;> grind

end Qwe.Rauzy.Near
