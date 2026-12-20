import Qwe.Systems

/-! §4.1. Delete all positions disconnected from constants at once.
Contract the copies of the j-th position of variable x into one node.
Constant places with the same letter can be identified since only
reachability from the set of constant places is at issue. An edge is a
pair of places aligned at the same index of an expanded equation. -/
namespace Qwe.Anchors
abbrev Node := Nat × Option (Nat × Nat)

def nodes (h : Val) : Sym → List Node
  | .con a => [(a,none)]
  | .var x => (h x).zipIdx.map (fun p => (p.1, some (x,p.2)))

def row (h : Val) (u : Word) := u.flatMap (nodes h)

theorem letters (h : Val) (u : Word) :
    (row h u).map Prod.fst = eval h u := by
  induction u with
  | nil => rfl
  | cons a u ih =>
    change List.map _ (nodes h a ++ row h u) = image h a ++ eval h u
    rw [List.map_append, ih]
    cases a with
    | con => rfl
    | var x =>
      rw [nodes, List.map_map]
      exact congrArg (· ++ eval h u) (List.zipIdx_map_fst 0 (h x))

def Edge (s : System) (h : Val) (a b : Node) : Prop :=
  ∃ e ∈ s, (a,b) ∈ (row h e.1).zip (row h e.2)

inductive Anchored (s : System) (h : Val) : Node → Prop where
  | constant (a : Nat) : Anchored s h (a,none)
  | forward {a b : Node} : Edge s h a b → Anchored s h a → Anchored s h b
  | backward {a b : Node} : Edge s h a b → Anchored s h b → Anchored s h a

open scoped Classical
noncomputable def keep (s : System) (h : Val) (a : Node) : List Nat :=
  if Anchored s h a then [a.1] else []

noncomputable def reduced (s : System) (h : Val) : Val :=
  fun x => (nodes h (.var x)).flatMap (keep s h)

theorem reduced_eval (s : System) (h : Val) (u : Word) :
    eval (reduced s h) u = (row h u).flatMap (keep s h) := by
  induction u with
  | nil => rfl
  | cons a u ih =>
    change image _ a ++ eval _ u = (nodes h a ++ row h u).flatMap _
    rw [List.flatMap_append, ih]
    cases a with
    | con c => simp [image,nodes,keep,Anchored.constant]
    | var => rfl

variable {s : System} {h : Val}

private theorem agree (u v : List Node) (eq : u.map Prod.fst = v.map Prod.fst)
    (edges : ∀ a b, (a,b) ∈ u.zip v → Edge s h a b) :
    u.flatMap (keep s h) = v.flatMap (keep s h) := by
  induction u generalizing v with
  | nil => cases v <;> simp_all
  | cons a u ih =>
    cases v with
    | nil => simp at eq
    | cons b v =>
      simp only [List.map_cons, List.cons.injEq] at eq
      have e := edges a b (by simp)
      have same : Anchored s h a ↔ Anchored s h b :=
        ⟨.forward e, .backward e⟩
      have head : keep s h a = keep s h b := by simp [keep,same,eq.1]
      have tail := ih v eq.2 (fun i j m => edges i j (List.mem_cons_of_mem _ m))
      rw [List.flatMap_cons, List.flatMap_cons, head, tail]

theorem reduce_solves (sol : sysSolves h s) : sysSolves (reduced s h) s := by
  intro e m
  unfold Solves
  rw [reduced_eval,reduced_eval]
  apply agree
  · rw [letters, letters]; exact sol e m
  · exact fun _ _ z => ⟨e,m,z⟩


private theorem shorter (s : System) (h : Val) (u : List Node) :
    (u.flatMap (keep s h)).length ≤ u.length ∧
      ((u.flatMap (keep s h)).length = u.length → ∀ a ∈ u, Anchored s h a) := by
  induction u with
  | nil => simp
  | cons a u ih =>
    obtain ⟨le,all⟩ := ih
    rw [List.flatMap_cons, List.length_append, List.length_cons]
    by_cases ha : Anchored s h a
    · rw [show keep s h a = [a.1] by simp [keep,ha], List.length_singleton]
      refine ⟨by omega, fun eq b m => ?_⟩
      rcases List.mem_cons.mp m with rfl | m
      · exact ha
      · exact all (by omega) b m
    · rw [show keep s h a = [] by simp [keep,ha], List.length_nil]
      exact ⟨by omega, fun eq => by omega⟩

private theorem row_test (s : System) (h : Val) (u : Word) :
    (eval (reduced s h) u).length ≤ (eval h u).length ∧
      ((eval (reduced s h) u).length = (eval h u).length →
        ∀ a ∈ row h u, Anchored s h a) := by
  rw [reduced_eval, ← letters h u, List.length_map]
  exact shorter _ _ _

private theorem total (s : System) (h : Val) (t : System) :
    common (reduced s h) t ≤ common h t ∧
    (common (reduced s h) t = common h t → ∀ e ∈ t,
      (eval (reduced s h) e.1).length = (eval h e.1).length) := by
  induction t with
  | nil => simp [common]
  | cons e t ih =>
    obtain ⟨le,all⟩ := ih
    have head := (row_test s h e.1).1
    change _ + common (reduced s h) t ≤ _ + common h t ∧
      (_ + common (reduced s h) t = _ + common h t → _)
    dsimp only
    refine ⟨by omega, fun eq f mf => ?_⟩
    rcases List.mem_cons.mp mf with rfl | mt
    · omega
    · exact all (by omega) f mt

def Minimum (s : System) (h : Val) : Prop :=
  sysSolves h s ∧ ∀ g, sysSolves g s → common h s ≤ common g s

/-- Existence follows from descent on the total common length. -/
theorem minimum_exists (s : System) (h : Val) (sol : sysSolves h s) :
    ∃ g, Minimum s g := by
  by_cases best : ∀ g, sysSolves g s → common h s ≤ common g s
  · exact ⟨h,sol,best⟩
  · simp only [Classical.not_forall] at best
    obtain ⟨g,hg,lt⟩ := best
    exact minimum_exists s g hg
termination_by common h s
decreasing_by omega

/-- The deletion argument of §4.1 works for arbitrary systems. -/
theorem every_position (min : Minimum s h) {e : Eqn} (mem : e ∈ s) :
    (∀ a ∈ row h e.1, Anchored s h a) ∧ (∀ b ∈ row h e.2, Anchored s h b) := by
  have good := reduce_solves min.1
  obtain ⟨le,all⟩ := total s h s
  have first := all (Nat.le_antisymm le (min.2 _ good)) e mem
  refine ⟨(row_test s h e.1).2 first, (row_test s h e.2).2 ?_⟩
  rw [← show eval (reduced s h) e.1 = _ from good e mem,
      ← show eval h e.1 = _ from min.1 e mem]
  exact first

end Qwe.Anchors
