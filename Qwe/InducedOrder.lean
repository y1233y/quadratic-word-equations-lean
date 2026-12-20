import Qwe.InducedGraph

/-! The two position orders on an arbitrary shortest path. -/
namespace Qwe.Rauzy.Return.Induced

variable {s t : State} {K : Nat → Prop} {q : Nat} {d r : Bool} {j k i a : Nat} {p : Nat → Nat}

theorem Route.forward (h : Route t K r j k p) (ok : Orders t K j)
    (l : i+1 < a) (b : a ≤ k) :
    pos t r (p i) < pos t r (p a) ∧ pos t (!r) (p i) < pos t (!r) (p a) := by
  induction i with
  | zero =>
    have c := h.induced l b
    have f := h.initial
    have g := h.high ok (by omega) b
    have ne := different ok.valid (!r) (ok.core.mem _ (h.live (Nat.zero_le _)))
      (ok.core.mem _ (h.live b)) (h.distinct (by omega) b)
    unfold Cross at c
    omega
  | succ i ih =>
    have c := h.induced l b
    have u := h.edge i (by omega)
    have neq := h.distinct (i := i+1) (by omega) b
    have mi := (ok.core.mem _ (h.live (i := i+1) (by omega)))
    have ma := (ok.core.mem _ (h.live b))
    have x := different ok.valid r mi ma neq
    have y := different ok.valid (!r) mi ma neq
    specialize ih (by omega)
    unfold Cross at c u
    omega

theorem Route.alternate (h : Route t K r j k p) (ok : Orders t K j)
    (l : i < k) :
    (i % 2 = 0 → pos t r (p i) < pos t r (p (i+1)) ∧ pos t (!r) (p (i+1)) < pos t (!r) (p i)) ∧
    (i % 2 = 1 → pos t r (p (i+1)) < pos t r (p i) ∧ pos t (!r) (p i) < pos t (!r) (p (i+1))) := by
  induction i with
  | zero =>
    have c := h.edge _ l
    have f := h.initial
    have g := h.high ok (i := 0+1) (by omega) l
    unfold Cross at c
    omega
  | succ i ih =>
    have c := h.edge _ l
    have f := h.forward ok (i := i) (a := i+1+1) (by omega) l
    specialize ih (by omega)
    unfold Cross at c
    omega

theorem Route.size (h : Route t K r j k p) (ok : Orders t K j) :
    k+1 ≤ t.1.length := by
  have nd : ((List.range (k+1)).map p).Nodup := by
    rw [List.Nodup,List.pairwise_map]
    apply List.Pairwise.imp_of_mem _ List.nodup_range
    intro i j a b ne eq
    have x := List.mem_range.mp a
    have y := List.mem_range.mp b
    rcases Nat.lt_trichotomy i j with l|l|l
    · exact False.elim (h.distinct l (by omega) eq)
    · exact False.elim (ne l)
    · exact False.elim (h.distinct l (by omega) eq.symm)
  have sub : (List.range (k+1)).map p ⊆ names t.1 := by
    intro i m
    obtain ⟨a,u,rfl⟩ := List.mem_map.mp m
    exact (ok.core.mem _ (h.live (Nat.le_of_lt_succ (List.mem_range.mp u))))
  simpa [names] using List.Nodup.length_le_of_subset nd sub

end Qwe.Rauzy.Return.Induced
