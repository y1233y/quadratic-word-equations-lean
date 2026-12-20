import Qwe.SelectGraphCore
import Qwe.SelectBasic

/-! The heads are adjacent. Every inside name is a head or a neighbor
of a head. For an outside name, every neighbor that is not outside
must be on one of the two arms. -/
namespace Qwe.Rauzy.Select
variable {s : State} {i j : Nat}

theorem heads_edge (v : Proper s) : Edge s (X s) (Y s) := by
  have ux := u_zero v
  have vy := v_zero v
  have diff := u_ne (x_mem v) (y_mem v) (xy v)
  unfold Edge
  omega

theorem inside_arm (a : Arm s i) : Inside s i := by
  refine ⟨a.1.1,fun h => ?_⟩
  rcases a.2 with ⟨e,_⟩ | ⟨_,e⟩
  · exact h.2.1 e
  · exact h.2.2 e

theorem inside_both (b : Both s i) : Inside s i :=
  ⟨b.1.1,fun h => h.2.1 b.2.1⟩

theorem near_head (v : Proper s) (h : Inside s i) :
    i = X s ∨ i = Y s ∨ Edge s (X s) i ∨ Edge s (Y s) i := by
  by_cases x : i = X s
  · exact .inl x
  by_cases y : i = Y s
  · exact .inr (.inl y)
  right; right
  have ux := u_zero v
  have vy := v_zero v
  by_cases r : Right s i
  · left
    have diff := u_ne h.1 (x_mem v) x
    unfold Right at r
    unfold Edge
    omega
  · right
    have l : Left s i := Classical.byContradiction (fun q => h.2 ⟨⟨h.1,x,y⟩,q,r⟩)
    have diff := v_ne v h.1 (y_mem v) y
    unfold Left at l
    unfold Edge
    omega

private theorem faces_arm (v : Proper s) (mi : Mem s i) (out : ¬ Outer s i)
    (h : Outer s j) (edge : Edge s i j) : Arm s i := by
  have x := u_zero v
  have y := v_zero v
  have uj := u_ne h.1.1 (y_mem v) h.1.2.2
  have vj := v_ne v h.1.1 (x_mem v) h.1.2.1
  have u := h.2.1
  have w := h.2.2
  unfold Left at u
  unfold Right at w
  unfold Edge at edge
  have other : Other s i := by
    refine ⟨mi,?_,?_⟩
    · intro e; rw [e] at edge; omega
    · intro e; rw [e] at edge; omega
  refine ⟨other,?_⟩
  have vis : ¬ (¬ Left s i ∧ ¬ Right s i) := fun p => out ⟨other,p⟩
  unfold Left Right at vis ⊢
  omega

/-- §10.2. A path starts on an arm and subsequently stays in O. -/
inductive OuterPath (s : State) : Nat → Nat → Prop where
  | first {w z} : Arm s w → Outer s z → Edge s w z → OuterPath s 1 z
  | more {k z t} : OuterPath s k z → Outer s t → Edge s z t → OuterPath s (k+1) t

theorem outer_reach (v : Proper s) (hi : Outer s i) : ∃ k, OuterPath s k i := by
  have all : ∀ j, Mem s j → Outer s j → ∃ k, OuterPath s k j := by
    apply connected v (fun j => Outer s j → ∃ k, OuterPath s k j)
    · intro h; exact False.elim (h.1.2.1 rfl)
    · intro z t mz _ edge prev h
      by_cases inside : Outer s z
      · obtain ⟨k,p⟩ := prev inside
        exact ⟨k+1,.more p h edge⟩
      exact ⟨1,.first (faces_arm v mz inside h edge) h edge⟩
  exact all i hi.1.1 hi

def Nearest (s : State) (k i : Nat) :=
  OuterPath s k i ∧ ∀ j, OuterPath s j i → k ≤ j

theorem outer_shortest {k} (p : OuterPath s k i) : ∃ n, Nearest s n i := by
  induction k using Nat.strongRecOn with
  | ind k ih =>
    by_cases q : ∃ j, j < k ∧ OuterPath s j i
    · obtain ⟨j,lt,t⟩ := q
      exact ih j lt t
    exact ⟨k,p,fun j t => Nat.le_of_not_gt (fun h => q ⟨j,h,t⟩)⟩

-- The first two edges w,z,t of a shortest path of length at least
-- two have no shortcut w,t. Each prefix is itself shortest.
theorem outer_first_three {k} (p : OuterPath s k i)
    (shortest : ∀ j, OuterPath s j i → k ≤ j) (long : 2 ≤ k) :
    ∃ w z t, Arm s w ∧ Outer s z ∧ Outer s t ∧ Edge s w z ∧ Edge s z t ∧ ¬ Edge s w t := by
  induction p with
  | first => omega
  | @more k z t prev ot edge ih =>
    by_cases n : 2 ≤ k
    · exact ih (fun j a => Nat.le_of_succ_le_succ (shortest _ (.more a ot edge))) n
    cases prev with
    | @first w _ a b e =>
      exact ⟨_,_,_,a,b,ot,e,edge,fun l => by
        have := shortest 1 (.first a ot l)
        omega⟩
    | more q _ _ => cases q <;> omega

theorem outer_good (v : Proper s) (no : ∀ {l}, Special s l → False)
    (hi : Outer s i) : ¬ Neg s i ∧ ∃ w, Arm s w ∧ Edge s w i := by
  obtain ⟨_,p⟩ := outer_reach v hi
  obtain ⟨k,q,minimal⟩ := outer_shortest p
  by_cases n : 2 ≤ k
  · obtain ⟨_,_,_,a,b,c,e,f,g⟩ := outer_first_three q minimal n
    exact False.elim (no (.outerPair a b c f e g))
  cases q with
  | first a _ e => exact ⟨fun neg => no (.outerNeg a hi e neg),_,a,e⟩
  | more q _ _ => cases q <;> omega

end Qwe.Rauzy.Select
