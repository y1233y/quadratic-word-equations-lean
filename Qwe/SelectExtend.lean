import Qwe.SelectPatch
import Qwe.SelectValues

/-! §10.2, negative names in D. Choose the largest of −1, 0 and 1
which satisfies every upper bound from a fixed occurrence. A lower bound
and an upper bound can be checked together in one three-name patch.
Opposite order of the free names then gives monotonicity in both rows. -/
namespace Qwe.Rauzy.Select
namespace Patches

variable {s : State} (p : Patches s) {i j k : Nat}

private def Fixed (s : State) (i : Nat) := Inside s i ∧ ¬ Free s i

private theorem inner (h : Free s i) : Inside s i :=
  ⟨h.1.1.1,fun e => e.2.1 h.1.2.1⟩

private theorem patch (hi : Inside s i) (aj : Fixed s j) (ak : Fixed s k) :
    ∃ f g, Values s [i,j,k] f g ∧
      f j = p.a j ∧ g j = p.b j ∧ f k = p.a k ∧ g k = p.b k := by
  have sub : ∀ z ∈ [i,j,k], Inside s z := by
    intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl|rfl|rfl
    · exact hi
    · exact aj.1
    · exact ak.1
  obtain ⟨f,g,h,sync⟩ := p.solve [i,j,k] sub (by simp)
  obtain ⟨a,b⟩ := sync j (by simp [kept]) aj.2
  obtain ⟨c,d⟩ := sync k (by simp [kept]) ak.2
  exact ⟨f,g,h,a,b,c,d⟩

private theorem fixed_values (hi : Fixed s i) :
    (-1 ≤ p.a i ∧ p.a i ≤ 1) ∧ (-1 ≤ p.b i ∧ p.b i ≤ 1) ∧
      (Neg s i → p.b i = -p.a i) ∧ (¬Neg s i → p.b i = p.a i) := by
  obtain ⟨f,g,h,a,b,_⟩ := p.patch hi.1 hi hi
  have mem : i ∈ kept s [i,i,i] := by simp [kept]
  rw [←a,←b]
  exact ⟨h.up i mem,h.down i mem,h.rel i mem⟩

private theorem fixed_order (hi : Fixed s i) (hj : Fixed s j) :
    (U s i < U s j → p.a j ≤ p.a i) ∧ (V s i < V s j → p.b j ≤ p.b i) := by
  obtain ⟨f,g,h,a,b,c,d⟩ := p.patch hi.1 hi hj
  have mi : i ∈ kept s [i,i,j] := by simp [kept]
  have mj : j ∈ kept s [i,i,j] := by simp [kept]
  rw [←a,←b,←c,←d]
  exact ⟨h.u i mi j mj,h.v i mi j mj⟩

/-- Upper bounds from occurrences earlier on top or later below. -/
private def Upper (i : Nat) (z : Int) : Prop :=
  ∀ k, Fixed s k → (U s k < U s i → z ≤ p.a k) ∧ (V s i < V s k → z ≤ -p.b k)

private noncomputable def best (i : Nat) : Int := by
  classical
  exact if p.Upper i 1 then 1 else if p.Upper i 0 then 0 else -1

private theorem best_bounds (i : Nat) : -1 ≤ p.best i ∧ p.best i ≤ 1 := by
  unfold best
  split <;> try split
  all_goals omega

private theorem best_upper (i : Nat) : p.Upper i (p.best i) := by
  unfold best
  split
  · assumption
  split
  · assumption
  intro k hk
  obtain ⟨a,b,_⟩ := p.fixed_values hk
  constructor <;> intro <;> omega

private theorem greatest {z : Int} (hi : p.Upper i z) (le : z ≤ 1) : z ≤ p.best i := by
  unfold best
  split
  · exact le
  · rename_i one
    have ne : z ≠ 1 := fun e => one (e ▸ hi)
    split
    · omega
    · rename_i zero
      have nz : z ≠ 0 := fun e => zero (e ▸ hi)
      omega

/-- A single patch supplies a consistent value for the free name i
between the lower bound from j and the upper bound from k. -/
private theorem compatible (hi : Free s i) (hj : Fixed s j) (hk : Fixed s k) :
    ∃ z : Int,
      (U s i < U s j → p.a j ≤ z) ∧ (V s j < V s i → -p.b j ≤ z) ∧
      (U s k < U s i → z ≤ p.a k) ∧ (V s i < V s k → z ≤ -p.b k) := by
  obtain ⟨f,g,h,a,b,c,d⟩ := p.patch (inner hi) hj hk
  have mi : i ∈ kept s [i,j,k] := by simp [kept]
  have mj : j ∈ kept s [i,j,k] := by simp [kept]
  have mk : k ∈ kept s [i,j,k] := by simp [kept]
  have rev := (h.rel i mi).1 hi.2
  rw [←a,←b,←c,←d]
  exact ⟨f i,h.u i mi j mj,fun lt => by have := h.v j mj i mi lt; omega,
    h.u k mk i mi,fun lt => by have := h.v i mi k mk lt; omega⟩

private theorem best_lower (hi : Free s i) (hj : Fixed s j) :
    (U s i < U s j → p.a j ≤ p.best i) ∧ (V s j < V s i → -p.b j ≤ p.best i) := by
  obtain ⟨a,b,_⟩ := p.fixed_values hj
  constructor <;> intro lt <;> apply p.greatest _ (by omega) <;> intro k hk
  · obtain ⟨z,low,_,up,dn⟩ := p.compatible hi hj hk
    exact ⟨fun h => Int.le_trans (low lt) (up h), fun h => Int.le_trans (low lt) (dn h)⟩
  · obtain ⟨z,_,low,up,dn⟩ := p.compatible hi hj hk
    exact ⟨fun h => Int.le_trans (low lt) (up h), fun h => Int.le_trans (low lt) (dn h)⟩

private theorem best_order (hi : Free s i) (hj : Free s j)
    (lt : U s i < U s j) : p.best j ≤ p.best i := by
  have opp := p.opposite hi hj lt
  apply p.greatest _ (p.best_bounds _).2
  intro k hk
  obtain ⟨a,b⟩ := p.best_upper j k hk
  exact ⟨fun h => a (Nat.lt_trans h lt),fun h => b (Nat.lt_trans opp h)⟩


private noncomputable def above (i : Nat) := by
  classical
  exact if Free s i then p.best i else p.a i

private noncomputable def below (i : Nat) := by
  classical
  exact if Free s i then -p.best i else p.b i

private theorem values (hi : Inside s i) :
    (-1 ≤ p.above i ∧ p.above i ≤ 1) ∧
      (Neg s i → p.below i = -p.above i) ∧ (¬Neg s i → p.below i = p.above i) := by
  by_cases f : Free s i
  · simp [above,below,f,f.2,p.best_bounds]
  · obtain ⟨r,_,h⟩ := p.fixed_values ⟨hi,f⟩
    simpa [above,below,f] using And.intro r h

private theorem order (hi : Inside s i) (hj : Inside s j) :
    (U s i < U s j → p.above j ≤ p.above i) ∧
      (V s i < V s j → p.below j ≤ p.below i) := by
  by_cases a : Free s i <;> by_cases b : Free s j <;>
    simp only [above,below,a,b,↓reduceIte]
  · refine ⟨p.best_order a b,fun lt => ?_⟩
    have diff := u_ne hj.1 hi.1 (show j ≠ i by rintro rfl; omega)
    have rev : U s j < U s i := by
      apply Nat.lt_of_not_ge
      intro bad
      have out := p.opposite a b (Nat.lt_of_le_of_ne bad (Ne.symm diff))
      omega
    have dec := p.best_order b a rev
    omega
  · have lo := p.best_lower a ⟨hj,b⟩
    have up := p.best_upper i j ⟨hj,b⟩
    exact ⟨lo.1,fun h => by have := up.2 h; omega⟩
  · have lo := p.best_lower b ⟨hi,a⟩
    have up := p.best_upper j i ⟨hi,a⟩
    exact ⟨up.1,fun h => by have := lo.2 h; omega⟩
  · exact p.fixed_order ⟨hi,a⟩ ⟨hj,b⟩

private theorem assignments (v : Proper s) : Values s (interior s) p.above p.below := by
  have members (i : Nat) (hi : i ∈ kept s (interior s)) : Inside s i := by
    simp only [kept,List.mem_cons] at hi
    rcases hi with rfl|rfl|m
    · exact ⟨x_mem v,fun o => o.1.2.1 rfl⟩
    · exact ⟨y_mem v,fun o => o.1.2.2 rfl⟩
    · exact mem_interior.mp m
  obtain ⟨f,g,h,sync⟩ := p.solve [] (by simp) (by simp)
  have fx : ¬ Free s (X s) := fun x => x.1.1.2.1 rfl
  have fy : ¬ Free s (Y s) := fun y => y.1.1.2.2 rfl
  refine ⟨?_,?_,fun i hi => (p.values (members i hi)).1,
    fun i hi => (p.values (members i hi)).2,
    fun i hi j hj => (p.order (members i hi) (members j hj)).1,
    fun i hi j hj => (p.order (members i hi) (members j hj)).2⟩
  · rw [above,ite_eq_right fx,←(sync _ List.mem_cons_self fx).1,h.top]
  · rw [below,ite_eq_right fy,←(sync _ (List.mem_cons_of_mem _ List.mem_cons_self) fy).2,h.bot]

end Patches

theorem extend {s : State} (v : Proper s) (witness : Patches s) :
    ∃ a b, Values s (interior s) a b :=
  ⟨_,_,witness.assignments v⟩

end Qwe.Rauzy.Select
