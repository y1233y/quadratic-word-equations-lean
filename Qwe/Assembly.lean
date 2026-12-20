import Qwe.AssemblyMarks

/-!
# Proposition 11 from the structural lemmas in §6.5

The count is for runs of actual directed moves. A seven-marked detour
goes forwards on all three legs. Equality of the two visits to a
representative, including gap words, justifies deleting a loop.
-/
namespace Qwe.Rauzy

namespace Assembly

variable {G : Geometry} {K : Nat} {root s t : State} {as : List Act}

def PastA (root s : State) := Region root s ∧ ¬conditionA s

/-- Replace the part up to the last visit to the wider seven-marked
    neighborhood. The old path and two auxiliary paths witness that
    the two seven-marked states belong to the same component. -/
theorem bridge (claims : Structural G K) (good : Start root) (high : 6 ≤ G.mu root)
    {u : State} {a : Act} (d : Move s a u) (r : a.2.isR = true)
    (p : Along (PastA root) s as t) : Cost (afterR K root.1.length) s t := by
  rcases p.lastState G.Yplus with ok | ⟨v,pre,visit,old,post⟩
  · exact (outside claims good high ok).mono (by unfold afterR; omega)
  · obtain ⟨q,pq,hq,toQ⟩ := claims.entry good high p.start.1 (d.bothNegative r) p.start.2
    obtain ⟨q',pq',hq',fromQ'⟩ := visit
    have aux := Linked.edge p.start.1.1 pq toQ
    have inComponent := p.start.1.2.2.trans aux
    have middle := Linked.edge old.start.1.1 old.last.1.1 (Cost.of_path old.path)
    have compatible : Linked q q' :=
      aux.symm.trans (middle.trans (.symm (.edge pq' old.last.1.1 fromQ')))
    have through := claims.connect good high pq pq' inComponent compatible hq hq'
    rw [p.start.1.2.1] at toQ
    rw [old.last.1.2.1] at fromQ'
    have back := fromQ'.mono (Nat.mul_le_mul_right _ claims.radius)
    have detour := (toQ.trans through).trans back
    rcases post with rfl | ⟨y,b,bs,m,rest⟩
    · exact detour.mono (by unfold afterR; omega)
    · exact ((detour.trans (single m)).trans (outside claims good high rest)).mono
        (by unfold afterR; omega)

/-- Before the first R move every negative win increases the number
    of negative variables. The original path determines the first R. -/
theorem past (claims : Structural G K) (good : Start root) (high : 6 ≤ G.mu root)
    (p : Along (PastA root) s as t) : Cost (afterA K root.1.length) s t := by
  rcases p.firstAction (fun a => a.2.isR) with ok | ⟨x,y,a,us,vs,rfl,q,h,d,r,w⟩
  · exact (noR claims.positive (p.imp (fun _ m => m.1)) ok).mono (by unfold afterA; omega)
  · have cheap := noR claims.positive (q.imp (fun _ m => m.1)) h
    exact cheap.trans (bridge claims good high d r (.cons q.last d w))

/-- Splitting at the last visit to condition A also handles a path
    which ends there and a path which never satisfies condition A. -/
theorem assemble (claims : Structural G K) (good : Start root) (high : 6 ≤ G.mu root)
    (p : Along (Region root) s as t) : Cost (whole K root.1.length) s t := by
  rcases p.lastState conditionA with ok | ⟨x,pre,h,q,post⟩
  · exact (past claims good high ok).mono (by unfold whole; omega)
  · have cheap := initial claims.positive q h
    rcases post with rfl | ⟨y,b,bs,m,rest⟩
    · exact cheap.mono (by unfold whole; omega)
    · exact cheap.trans ((single m).trans (past claims good high rest))

end Assembly

/-- Proposition 11, conditional only on the named structural inputs. -/
theorem labelled_bound {G : Geometry} {K : Nat} (claims : Structural G K)
    {s t : State} {as : List Act} (valid : Valid s) (distinct : Distinct s)
    (irred : Irred t) (path : Path s as t) (tag : Labelled s) :
    Cost (Assembly.coefficient K * s.1.length ^ 12) s t := by
  have pos : 0 < s.1.length := by
    obtain ⟨x,y,u,v,top,_,_⟩ := distinct
    have h := congrArg List.length top
    simpa [forget,strip,names] using
      (show 0 < (forget s).1.names.length by rw [h]; simp)
  by_cases small : G.mu s ≤ 5
  · exact (claims.small valid distinct irred path tag small).mono (Assembly.small_le _ _ pos)
  · have p := Assembly.regionPath path valid distinct irred (.refl s) rfl
    exact (Assembly.assemble claims ⟨p.start.1,tag⟩ (by omega) p).mono (Assembly.total_le _ _ pos)

theorem proposition11_of_structural {G : Geometry} {K : Nat} (claims : Structural G K) :
    Proposition11 (Assembly.coefficient K) := by
  apply labelled_iff.mp
  intro s t as v d h p
  have vt : Valid (tagged s) := by simpa [Valid,tagged] using v
  have dt : Distinct (tagged s) := by
    apply (distinct_fill (contents s) _).mp
    rwa [fill_tagged v]
  simpa [tagged] using labelled_bound claims vt dt h p ⟨s,v,rfl⟩

/-- Independent constants may be supplied for the different lemmas. -/
theorem proposition11_from_lemmas {G : Geometry}
    (small : ∃ k, G.Small k)
    (positive : ∃ k, PositiveBound k)
    (entry : ∃ k, G.Entry k)
    (connect : ∃ k, G.Connect k)
    (representatives : ∃ k, G.Representatives k)
    (noReturn : G.NoReturn) : ∃ C, Proposition11 C := by
  obtain ⟨a,A⟩ := small
  obtain ⟨b,B⟩ := positive
  obtain ⟨c,C⟩ := entry
  obtain ⟨d,D⟩ := connect
  obtain ⟨e,E⟩ := representatives
  let K := G.C₁ + a + b + c + d + e
  refine ⟨_,proposition11_of_structural (G := G) (K := K) ⟨?_,?_,?_,?_,?_,?_,noReturn⟩⟩
  · unfold K; omega
  · intro s t as v z i p tag h
    exact (A v z i p tag h).mono (Nat.mul_le_mul_right _ (by unfold K; omega))
  · intro s t as v z i p h
    exact (B v z i p h).mono (Nat.mul_le_mul_right _ (by unfold K; omega))
  · intro root s good high reg heads away
    obtain ⟨q,f,m,cost⟩ := C good high reg heads away
    exact ⟨q,f,m,cost.mono (Nat.mul_le_mul_right _ (by unfold K; omega))⟩
  · intro root s t good high ps pt parent linked ms mt
    exact (D good high ps pt parent linked ms mt).mono
      (Nat.mul_le_mul_right _ (by unfold K; omega))
  · intro root good high
    obtain ⟨pool,le,visits⟩ := E root good high
    have up : e * root.1.length ≤ K * root.1.length :=
      Nat.mul_le_mul_right _ (by unfold K; omega)
    refine ⟨pool,Nat.le_trans le up,?_⟩
    intro s reg x y
    obtain ⟨v,mv,f,g⟩ := visits s reg x y
    exact ⟨v,mv,f.mono up,g.mono up⟩

end Qwe.Rauzy
