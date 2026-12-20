import Qwe.AssemblyClaims
import Qwe.AssemblyBudget
import Qwe.RauzyCore

/-!
# Cost of an interval with few negative wins

The projection to signed rows is used for counting only. Each path
replacement and every retained step acts on the full states with gaps.
-/
namespace Qwe.Rauzy.Assembly

variable {G : Geometry} {K : Nat} {root s t : State} {as : List Act}

theorem zero (s : State) : Cost 0 s s := Cost.of_path (.nil s)

theorem single {a : Act} (d : Move s a t) : Cost 1 s t :=
  Cost.of_path (.cons d (.nil t))

theorem regionPath (p : Path s as t) (v : Valid s) (d : Distinct s) (i : Irred t)
    (link : Linked root s) (len : s.1.length = root.1.length) :
    Along (Region root) s as t := by
  induction p with
  | nil => exact .nil ⟨⟨v,d,i⟩,len,link⟩
  | @cons s y t a as m p ih =>
    have v' := m.valid v
    have eq : s.1.length = y.1.length := (Path.cons m (.nil y)).length
    have here : Proper s := ⟨v,d,m.irred v (p.irred v' i)⟩
    have there : Proper y := ⟨v',m.distinct,p.irred v' i⟩
    exact .cons ⟨here,len,link⟩ m
      (ih v' m.distinct i (link.trans (.edge here there (single m))) (eq.symm.trans len))

def wins (as : List Act) := Negative.negWins (as.map Prod.snd)

private theorem none_count {f : Negative.Event → Bool} (h : ∀ a ∈ as, f a.2 = false) :
    (as.map Prod.snd).countP f = 0 := by
  rw [List.countP_map,List.countP_eq_zero]
  intro a ha
  simp [Function.comp_apply,h a ha]

private theorem positive_only (base : PositiveBound K) (p : Along (Region root) s as t)
    (ok : OnlyS as) : Cost (K * root.1.length ^ 10) s t := by
  have h := base p.start.1.1 p.start.1.2.1 p.last.1.2.2 p.path ok
  rw [p.start.2.1] at h
  exact h

/-- Consecutive positive wins are treated as a single block, regardless
    of the number of switches of the winning row. -/
theorem count {s : State} {as : List Act} (base : PositiveBound K) (p : Along (Region root) s as t) :
    Cost ((wins as + 1) * block K root.1.length) s t := by
  rcases p.firstAction (fun a => a.2.negWin) with ok | ⟨x,y,a,us,vs,rfl,q,h,m,e,r⟩
  · apply (positive_only base p ok).mono
    rw [wins,Negative.negWins,none_count (f := Negative.Event.negWin) ok]
    simp [block]
  · have left := (positive_only base q h).trans (single m)
    have tail := count base r
    have cnt : wins (us ++ a :: vs) = wins vs + 1 := by
      rw [wins,Negative.negWins,List.map_append,List.countP_append,
        none_count (f := Negative.Event.negWin) h,List.map_cons,List.countP_cons]
      simp [e,wins,Negative.negWins]
    rw [cnt,Nat.succ_mul,Nat.add_comm]
    exact left.trans tail
termination_by as.length
decreasing_by subst_vars; simp; omega

theorem few (base : PositiveBound K) (p : Along (Region root) s as t)
    (c : wins as ≤ 3 * root.1.length) : Cost (interval K root.1.length) s t :=
  (count base p).mono (Nat.mul_le_mul_right _ (Nat.succ_le_succ c))

theorem length_eq (h : Region root s) : (forget s).1.names.length = root.1.length := by
  change (names s.1).length = _
  simpa [names] using h.2.1

theorem initial (base : PositiveBound K) (p : Along (Region root) s as t)
    (last : conditionA t) : Cost (interval K root.1.length) s t := by
  have h := (Negative.initial_bound (p.path.forget p.start.1.1) p.start.1.1 last).2
  rw [length_eq p.start] at h
  apply few base p
  unfold wins
  omega

theorem noR (base : PositiveBound K) (p : Along (Region root) s as t)
    (no : ∀ a ∈ as, a.2.isR = false) : Cost (interval K root.1.length) s t := by
  have h := Negative.negative_win_upper (p.path.forget p.start.1.1) p.start.1.1
  rw [length_eq p.start, Negative.rCount, none_count (f := Negative.Event.isR) no] at h
  apply few base p
  unfold wins
  omega

def Outside (G : Geometry) (root s : State) :=
  (Region root s ∧ ¬conditionA s) ∧ ¬G.Yplus s

theorem unmarked (claims : Structural G K) (good : Start root) (high : 6 ≤ G.mu root)
    (p : Along (fun x => Outside G root x ∧ ¬G.X x) s as t) :
    Cost (interval K root.1.length) s t := by
  have nr := claims.noReturn good high (p.imp (by
    intro x h
    refine ⟨h.1.1.1,h.1.1.2,h.2,?_⟩
    rintro ⟨q,hq,mark,c⟩
    exact h.1.2 ⟨q,hq,mark,c.mono (Nat.mul_le_mul_right _ G.order)⟩))
  have q : Along (Region root) s as t := p.imp (fun _ h => h.1.1.1)
  have h := (Negative.noReturn_bound (q.path.forget q.start.1.1) q.start.1.1 nr).2
  rw [length_eq q.start] at h
  exact few claims.positive q h

end Qwe.Rauzy.Assembly
