import Qwe.SelectOrder

/-! Local data for §10.2. Fixing one name on an arm leaves three
additional slots in any projection on at most six names. -/
namespace Qwe.Rauzy.Select

def Free (s : State) (i : Nat) := Both s i ∧ Neg s i

noncomputable def interior (s : State) : List Nat := by
  classical
  exact (names s.1).filter fun i => decide (Inside s i)

theorem mem_interior {s : State} {i : Nat} : i ∈ interior s ↔ Inside s i := by
  classical
  simp only [interior,List.mem_filter,decide_eq_true_eq]
  exact ⟨And.right,fun h => ⟨h.1,h⟩⟩

/-- On the names other than negative members of D, all chosen local
witnesses agree with one assignment. -/
structure Patches (s : State) where
  a : Nat → Int
  b : Nat → Int
  opposite : ∀ {i j}, Free s i → Free s j → U s i < U s j → V s j < V s i
  solve : ∀ (l : List Nat), (∀ i ∈ l, Inside s i) → l.length ≤ 3 →
    ∃ f g, Values s l f g ∧ ∀ i ∈ kept s l, ¬ Free s i → f i = a i ∧ g i = b i

end Qwe.Rauzy.Select
