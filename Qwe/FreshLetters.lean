import Qwe.Letters

/-! §4.1. Names for the position paths. Both places at a position and the
two copies of each variable position carry the same new letter. We use a
port index as the new letter and retain its old colour for decoding. -/
namespace Qwe.Dual
namespace Fresh

abbrev Links := List (LP × LP)

/-- A set of places closed under crossing a vertex and following an edge. -/
def Closed (l : Links) (F : LP → Prop) :=
  (∀ p ∈ l, F p.1 ↔ F p.2) ∧
  (∀ i d, F (.inr (i,d)) ↔ F (.inr (i,!d)))

def component (l : Links) (x : LP) : LP → Prop :=
  fun y => ∀ F, Closed l F → (F x ↔ F y)

theorem own (l : Links) (x : LP) : component l x x := fun _ _ => Iff.rfl

theorem equal {l : Links} {x y : LP} (h : component l x y) :
    component l x = component l y := by
  funext z
  apply propext
  exact ⟨fun k F c => (h F c).symm.trans (k F c), fun k F c => (h F c).trans (k F c)⟩

/-- Exactly one letter per component, with decoding on all occupied places.
The equality in each row position gives the relabeled solution; agreement
on internal pairs makes the two copies of a variable identical. -/
structure Labels (l : Links) (g : Val) (a : LP → Nat) (d : Nat → Nat) : Prop where
  exact_class : ∀ x ∈ ports l, ∀ y ∈ ports l, a x = a y ↔ component l x y
  at_vertex : ∀ p ∈ l, a p.1 = a p.2
  along_edge : ∀ i b, a (.inr (i,b)) = a (.inr (i,!b))
  original : ∀ x ∈ ports l, d (a x) = colour g x

theorem relabel {g : Val} {l : Links} (col : ∀ p ∈ l, colour g p.1 = colour g p.2) :
    ∃ a d, Labels l g a d := by
  classical
  let rep (C : LP → Prop) : LP :=
    if h : ∃ v ∈ ports l, C v then Classical.choose h else .inl (0,0)
  let a (x : LP) := (ports l).idxOf (rep (component l x))
  let d (n : Nat) := colour g ((ports l)[n]?.getD (.inl (0,0)))
  have chosen (x : LP) (m : x ∈ ports l) :
      rep (component l x) ∈ ports l ∧ component l x (rep (component l x)) := by
    have h : ∃ v ∈ ports l, component l x v := ⟨x,m,own _ _⟩
    simpa only [rep,dite_eq_left h] using Classical.choose_spec h
  have lookup (x : LP) (m : x ∈ ports l) :
      (ports l)[a x]?.getD (.inl (0,0)) = rep (component l x) := by
    have lt := List.idxOf_lt_length_of_mem (chosen x m).1
    simp only [a,List.getElem?_eq_getElem lt,List.getElem_idxOf lt, Option.getD_some]
  have same (x y : LP) (h : component l x y) : a x = a y := by
    unfold a
    rw [equal h]
  refine ⟨a,d,?_,?_,?_,?_⟩
  · intro x m y n
    refine ⟨fun h => ?_,same _ _⟩
    have z := lookup x m
    rw [h,lookup y n] at z
    intro F c
    have py := (chosen y n).2 F c
    rw [z] at py
    exact ((chosen x m).2 F c).trans py.symm
  · exact fun p m => same _ _ (fun F h => h.1 p m)
  · exact fun i b => same _ _ (fun F h => h.2 i b)
  · intro x m
    unfold d
    rw [lookup x m]
    apply ((chosen x m).2 (fun y => colour g y = colour g x) ?_).mp rfl
    exact ⟨fun p h => by simp only [col p h], fun i b => Iff.rfl⟩

end Fresh
end Qwe.Dual
