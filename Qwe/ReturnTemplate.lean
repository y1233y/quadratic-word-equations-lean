import Qwe.ReturnSeparate
import Qwe.InvRank

/-! A rank certificate for the separated case. Coalesce every
class of identical columns of the 15-name matrix, including classes
that contain a pivot name. The resulting 8 by 8 matrix has two
independent kernel vectors. Repeated classes do not increase rank. -/
namespace Qwe.Rauzy.Return.Template
open Select Inversion

def exampleRow : Local.Row := [7,2,4,-3,-8,6,1,-5]
def model := Finite.state exampleRow

theorem proper : Proper model :=
  ⟨by unfold Valid; decide,
    ⟨1,7,[2,3,4,5,6,7,8],[2,4,3,8,6,1,5],rfl,rfl,by decide⟩, Finite.irred (by decide)⟩

private def vector (a b : Bool) : Bits :=
  fun i => if i = 1 ∨ i = 6 ∨ i = 7 then a else
           if i = 2 ∨ i = 5 ∨ i = 8 then b else false

theorem small : Marked.mu model ≤ 5 := by
  have sp : Spans (mat model) (names model.1) [3,4,5,6,7,8] := by
    have check : ∀ a b : Bool,
        (names model.1).all (fun i => !(dot (mat model) (names model.1) (vector a b) i)) = true :=
      by decide +kernel
    intro x
    refine ⟨vector (x 1) (x 2),fun i m => ?_,?_⟩
    · simpa using List.all_eq_true.mp (check (x 1) (x 2)) i m
    · intro i m n
      change i ∈ [1,2,3,4,5,6,7,8] at m
      simp at m n
      have alt : i = 1 ∨ i = 2 := by grind
      rcases alt with rfl|rfl <;> rfl
  have hi := span_bound proper sp
  rw [Marked.mu_eq proper.1 proper.2.1]
  change 9 ≤ Marked.cycles model + 6 at hi
  change 8 - Marked.cycles model ≤ 5
  omega

def entry (x y : Nat) := if x = 0 ∨ y = 0 then false else mat model x y

theorem symmetric (x y : Nat) (hx : x ≤ 8) (hy : y ≤ 8) : entry x y = entry y x := by
  unfold entry
  by_cases h : x = 0 ∨ y = 0
  · rw [ite_eq_left h,ite_eq_left h.symm]
  obtain ⟨nx,ny⟩ := not_or.mp h
  have mem : ∀ n, n ≤ 8 → n ≠ 0 → Mem model n := by
    intro n le ne
    change n ∈ [1,2,3,4,5,6,7,8]
    simp; omega
  rw [ite_eq_right h,ite_eq_right (not_or.mpr ⟨ny,nx⟩)]
  exact Inversion.symmetric proper x (mem _ hx nx) y (mem _ hy ny)

variable {s : State} {f : Nat → Nat}

structure Represents (s : State) (f : Nat → Nat) : Prop where
  bound : ∀ i, Mem s i → f i ≤ 8
  pivot : ∃ i, Mem s i ∧ f i ≠ 0
  matrix : ∀ i, Mem s i → ∀ j, Mem s j → (f i ≠ 0 ∨ f j ≠ 0) →
    mat s i j = entry (f i) (f j)

/-- Zero labels represent the excluded common suffix (cell 10). -/
theorem Represents.present (h : Represents s f) (p : Proper s) :
    ∀ i, Mem s i → f i ≠ 0 := by
  have eq (i j : Nat) (mi : Mem s i) (mj : Mem s j) (adj : Edge s i j) :
      f i = 0 ↔ f j = 0 := by
    have ne : i ≠ j := by rintro rfl; exact adj (by simp)
    have yes := (edge p mi mj ne).mpr adj
    constructor
    · intro hi
      apply Classical.byContradiction
      intro nj
      rw [h.matrix i mi j mj (.inr nj),entry,ite_eq_left (.inl hi)] at yes
      contradiction
    · intro hj
      apply Classical.byContradiction
      intro ni
      rw [h.matrix i mi j mj (.inl ni),entry,ite_eq_left (.inr hj)] at yes
      contradiction
  have all := connected p (fun i => f (X s) = 0 ↔ f i = 0) Iff.rfl
    (fun mi mj a same => same.trans (eq _ _ mi mj a))
  obtain ⟨i,mi,ni⟩ := h.pivot
  exact fun j mj nj => ni ((all i mi).mp ((all j mj).mpr nj))

theorem Represents.bound_mu (h : Represents s f) (p : Proper s) : Marked.mu s ≤ 5 := by
  obtain ⟨q,sub,nd,full,len⟩ := max_full p
  have eq : ∀ i ∈ q, ∀ j ∈ q, mat model (f i) (f j) = mat s i j := by
    intro i hi j hj
    have nz := h.present p i (sub hi)
    rw [h.matrix i (sub hi) j (sub hj) (.inl nz),entry,
      ite_eq_right (not_or.mpr ⟨nz,h.present p j (sub hj)⟩)]
  have distinct : (q.map f).Nodup := by
    apply List.pairwise_map.mpr
    apply List.Pairwise.imp_of_mem _ nd
    intro i j hi hj ne e
    obtain ⟨v,sol⟩ := full.solve nd (fun a => a == i)
    have same : dot (mat s) q v i = dot (mat s) q v j := by
      apply Chords.parity_congr
      intro z hz
      rw [←eq i hi z hz,←eq j hj z hz,e]
    rw [sol i hi,sol j hj] at same
    simp [Ne.symm ne] at same
  have inc : q.map f ⊆ names model.1 := by
    intro i hi
    obtain ⟨z,m,rfl⟩ := List.mem_map.mp hi
    have nz := h.present p z (sub m)
    have le := h.bound z (sub m)
    change f z ∈ [1,2,3,4,5,6,7,8]
    simp; omega
  have hi := full_mu proper (full.map eq) distinct inc
  rw [List.length_map,len] at hi
  have := small
  omega

end Qwe.Rauzy.Return.Template
