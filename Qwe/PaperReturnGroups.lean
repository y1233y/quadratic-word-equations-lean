import Qwe.PaperReturnRead

/-! Delete the last cell, a common suffix when present. The surviving
names over each position of the template form an interval in both
orders. Its internal orders agree for positive names and are opposite
for negative names. -/
namespace Qwe.Rauzy.Return.Paper
open Select Template

variable {s t : State} {f : Nat → Nat} {d : Bool} {u : List Nat} {x y : Nat}

structure Groups (s t : State) (d : Bool) (f : Nat → Nat) : Prop where
  mem : ∀ {x}, Mem s x → Mem t (f x)
  top : f (head s d) = X t
  bottom : f (head s (!d)) = Y t
  signs : ∀ {x}, Mem s x → Negative.negative (forget s) x = Negative.negative (forget t) (f x)
  order : ∀ {x y}, Mem s x → Mem s y → f x ≠ f y →
    (pos s d x < pos s d y ↔ U t (f x) < U t (f y)) ∧
    (pos s (!d) x < pos s (!d) y ↔ V t (f x) < V t (f y))
  parallel : ∀ {x y}, Mem s x → Mem s y → x ≠ y → f x = f y → (Edge s x y ↔ Select.Neg s x)

theorem edge_iff (s : State) (d : Bool) (i j : Nat) :
    Edge s i j ↔ (lt s d i j ^^ lt s (!d) i j) = true := by
  cases d <;> change (¬(U s i < U s j ↔ V s i < V s j)) ↔ _
  · change _ ↔ (decide (U s i < U s j) ^^ decide (V s i < V s j)) = true
    by_cases u : U s i < U s j <;> by_cases v : V s i < V s j <;> simp [u,v]
  · change _ ↔ (decide (V s i < V s j) ^^ decide (U s i < U s j)) = true
    by_cases u : U s i < U s j <;> by_cases v : V s i < V s j <;> simp [u,v]

private theorem first (h : Base s d u) : number s d u (head s d) = X fifteen := by
  obtain ⟨v,e⟩ := List.head?_eq_some_iff.mp h.top.2.2
  simp only [number,e,List.mem_cons_self,ite_true,List.idxOf_cons_self]
  rfl

private theorem last (h : Base s d u) : number s d u (head s (!d)) = Y fifteen := by
  obtain ⟨v,e⟩ := List.head?_eq_some_iff.mp h.bot.2.2
  have m : head s (!d) ∈ u := List.mem_reverse.mp (by rw [e]; exact List.mem_cons_self)
  have idx := h.rev_idx m
  have le := List.idxOf_lt_length_of_mem m
  rw [e,List.idxOf_cons_self] at idx
  rw [h.len] at le
  rw [number,ite_eq_left m,show u.idxOf (head s (!d)) = 4 by omega]
  rfl

private theorem across (h : Base s d u) (mx : Mem s x) (my : Mem s y)
    (diff : number s d u x ≠ number s d u y) :
    (pos s d x < pos s d y ↔ U fifteen (number s d u x) < U fifteen (number s d u y)) ∧
    (pos s (!d) x < pos s (!d) y ↔ V fifteen (number s d u x) < V fifteen (number s d u y)) := by
  have z := comparison h mx my (fun e => diff (congrArg _ e))
  simpa only [agrees,ite_eq_right diff,Bool.and_eq_true,beq_iff_eq,lt,decide_eq_decide] using z

private theorem live (h : Base s d u) : ∀ x, Mem s x → Mem fifteen (number s d u x) := by
  apply connected h.std.ok
  · rcases nondist d false with e|e
    · change Mem fifteen (number s d u (head s false))
      rw [e,first h]
      exact x_mem proper
    · change Mem fifteen (number s d u (head s false))
      rw [e,last h]
      exact y_mem proper
  intro i j mi mj ed ok
  rcases (info h mj).1 with endcell|good
  · have lt1 : U fifteen (number s d u i) < U fifteen 16 :=
      List.idxOf_lt_length_of_mem ok
    have lt2 : V fifteen (number s d u i) < V fifteen 16 :=
      List.idxOf_lt_length_of_mem (proper.1.2.mem_iff.mp ok)
    rw [←endcell] at lt1 lt2
    have ne : number s d u i ≠ number s d u j :=
      fun e => Nat.lt_irrefl _ (e ▸ lt1)
    obtain ⟨a,b⟩ := across h mi mj ne
    rw [edge_iff s d,lt,lt,decide_eq_true (a.mpr lt1),decide_eq_true (b.mpr lt2)] at ed
    contradiction
  exact good

theorem groups (h : Base s d u) : Groups s fifteen d (number s d u) := by
  refine ⟨fun m => live h _ m,first h,last h,fun m => (info h m).2,
    fun mx my ne => across h mx my ne,?_⟩
  intro i j mi mj ne same
  have z := comparison h mi mj ne
  have no : number s d u i ≠ 16 :=
    fun e => (by unfold Mem; decide : ¬Mem fifteen 16) (e ▸ live h i mi)
  simp only [agrees,ite_eq_left same,Bool.or_eq_true,beq_iff_eq] at z
  rw [edge_iff s d,z.resolve_left no,Select.Neg,(info h mi).2]

/-- Each nonempty group is an interval, even if other cells are empty. -/
theorem Groups.interval (h : Groups s t d f) {i j k : Nat}
    (a : Mem s i) (b : Mem s j) (c : Mem s k)
    (r : Bool) (ij : pos s r i < pos s r j) (jk : pos s r j < pos s r k)
    (ik : f i = f k) : f i = f j := by
  apply Classical.byContradiction
  intro neq
  have w := h.order a b neq
  have z := h.order b c (fun e => neq (ik.trans e.symm))
  rw [←ik] at z
  rcases nondist d r with rfl|rfl
  · exact Nat.lt_asymm (w.1.mp ij) (z.1.mp jk)
  · exact Nat.lt_asymm (w.2.mp ij) (z.2.mp jk)

end Qwe.Rauzy.Return.Paper
