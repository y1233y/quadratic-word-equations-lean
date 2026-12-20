import Qwe.AssemblyCount
import Qwe.AssemblyLoops

/-! Visit every four-marked neighborhood outside the last seven-marked
    neighborhood, then erase repeated representatives from the itinerary. -/

namespace Qwe.Rauzy.Assembly

variable {G : Geometry} {K : Nat} {root s t : State} {as : List Act} {pool : List State}

def Covers (G : Geometry) (K : Nat) (root : State) (pool : List State) :=
  ∀ s, Region root s → G.X s → ¬G.Yplus s →
    ∃ q ∈ pool, Cost (K * root.1.length) s q ∧ Cost (K * root.1.length) q s

theorem marked {s : State} {as : List Act} (claims : Structural G K) (good : Start root) (high : 6 ≤ G.mu root)
    (cover : Covers G K root pool) (p : Along (Outside G root) s as t) :
    ∃ l, l ⊆ pool ∧
      Front (Cost (firstLeg K root.1.length)) (Cost (leg K root.1.length)) s l t := by
  rcases p.firstState G.X with ok | ⟨x,vs,hx,tail,len,pre⟩
  · exact ⟨[],List.nil_subset _,.done ((unmarked claims good high ok).mono
      (by unfold firstLeg; omega))⟩
  · have before : Cost (interval K root.1.length + 1) s x := by
      rcases pre with rfl | ⟨y,us,a,q,d⟩
      · exact (zero _).mono (Nat.zero_le _)
      · exact (unmarked claims good high q).trans (single d)
    obtain ⟨v,mv,out,back⟩ := cover x tail.start.1.1 hx tail.start.2
    have first : Cost (firstLeg K root.1.length) s v := before.trans out
    cases tail with
    | nil =>
      refine ⟨[v],?_,.via first (.done (back.mono ?_))⟩
      · simpa
      · unfold leg; omega
    | @cons _ y _ b bs _ d r =>
      obtain ⟨l,sub,hops⟩ := marked claims good high cover r
      refine ⟨v::l,?_,.via first (hops.prepend ?_)⟩
      · intro w hw
        rcases List.mem_cons.mp hw with rfl | hw
        · exact mv
        · exact sub hw
      · intro z h
        exact (back.trans (single d)).trans h
termination_by as.length
decreasing_by subst_vars; simp at len; omega

/-- Regardless of the original number of visits, only the size of the
    representative pool contributes to the number of retained legs. -/
theorem outside (claims : Structural G K) (good : Start root) (high : 6 ≤ G.mu root)
    (p : Along (Outside G root) s as t) : Cost (suffix K root.1.length) s t := by
  obtain ⟨pool,bound,cover⟩ := claims.representatives root good high
  obtain ⟨l,sub,front⟩ := marked claims good high cover p
  have hops : Hops (Cost (leg K root.1.length)) s l t :=
    front.prepend (fun _ h => h.mono (by unfold leg; omega))
  have h := hops.bounded sub (fun a b => a.trans b) (fun le a => a.mono le)
  exact h.mono (Nat.mul_le_mul_right _ (Nat.succ_le_succ bound))

end Qwe.Rauzy.Assembly
