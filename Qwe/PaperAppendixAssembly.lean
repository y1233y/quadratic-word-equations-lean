import Qwe.PaperAppendixWalk
import Qwe.MarkedClaims

/-!
Appendix B, §6.5 with the linear bound on positive runs.
An interval of O(n) wins is now quadratic. Apply the original
loop deletion theorem to its list of representatives, yielding a
cubic budget for the whole path.
-/
namespace Qwe.Rauzy.Appendix

def Cubic (C : Nat) : Prop :=
  ∀ {s t : State} {as : List Act}, Valid s → Distinct s → Irred t → Path s as t →
    Cost (C * s.1.length ^ 3) s t

/-- Lemma 17, the positive-winner clause. -/
def PositiveBound (K : Nat) : Prop :=
  ∀ {s t : State} {as : List Act}, Valid s → Distinct s → Irred t → Path s as t →
    OnlyS as → Cost (K * s.1.length ^ 1) s t

structure Structural (G : Geometry) (K : Nat) : Prop where
  radius : G.C₁ ≤ K
  small : G.Small K
  positive : PositiveBound K
  entry : G.Entry K
  connect : G.Connect K
  representatives : G.Representatives K
  noReturn : G.NoReturn

namespace Assembly
open Qwe.Rauzy.Assembly (zero single regionPath wins length_eq Outside Hops Front PastA)

/-- One positive-only block and one retained negative step. -/
def block (K n : Nat) := K * n ^ 1 + 1

/-- A segment with at most 3n negative wins. -/
def interval (K n : Nat) := (3 * n + 1) * block K n

/-- The first leg to a representative includes its outward trip. -/
def firstLeg (K n : Nat) := interval K n + 1 + K * n

/-- An interior leg also includes a return trip and a boundary step. -/
def leg (K n : Nat) := (K * n + 1) + firstLeg K n

def suffix (K n : Nat) := (K * n + 1) * leg K n

def afterR (K n : Nat) := 3 * (K * n) + 1 + suffix K n

def afterA (K n : Nat) := interval K n + afterR K n

def whole (K n : Nat) := interval K n + (1 + afterA K n)

def coefficient (K : Nat) := (K + 1) * (6 * (K + 1)) + 11 * (K + 1)

private theorem product {a b n c d i j : Nat} (h : a ≤ c * n ^ i) (k : b ≤ d * n ^ j) :
    a * b ≤ (c * d) * n ^ (i+j) := by
  refine Nat.le_trans (Nat.mul_le_mul h k) ?_
  apply Nat.le_of_eq
  rw [Nat.pow_add]
  ac_rfl

theorem interval_le (K n : Nat) (pos : 0 < n) :
    interval K n ≤ 4 * (K + 1) * n ^ 2 := by
  have l : 3*n+1 ≤ 4 * n ^ 1 := by rw [Nat.pow_one]; omega
  have r : block K n ≤ (K + 1) * n ^ 1 := by
    unfold block
    rw [Nat.add_mul, Nat.one_mul]
    have := Nat.one_le_pow 1 n pos
    omega
  exact product l r

theorem total_le (K n : Nat) (pos : 0 < n) :
    whole K n ≤ coefficient K * n ^ 3 := by
  have low : K*n+1 ≤ (K+1) * n ^ 1 := by
    rw [Nat.pow_one,Nat.add_mul,Nat.one_mul]; omega
  have hi : leg K n ≤ 6 * (K + 1) * n ^ 2 := by
    have one := Nat.le_trans low
      (Nat.mul_le_mul_left (K + 1) (Nat.pow_le_pow_right pos (show 1 ≤ 2 by decide)))
    have four := interval_le K n pos
    rw [leg,firstLeg,Nat.mul_assoc]
    rw [Nat.mul_assoc] at four
    omega
  have tail : suffix K n ≤ (K + 1) * (6 * (K + 1)) * n ^ 3 := product low hi
  have m := Nat.le_trans (interval_le K n pos)
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right pos (show 2 ≤ 3 by decide)))
  have u := Nat.le_trans low
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right pos (show 1 ≤ 3 by decide)))
  rw [Nat.mul_assoc] at m
  rw [whole,afterA,afterR,coefficient,Nat.add_mul ((K+1) * (6 * (K+1))),Nat.mul_assoc 11]
  omega

theorem small_le (K n : Nat) (pos : 0 < n) :
    K * n ^ 2 ≤ coefficient K * n ^ 3 := by
  refine Nat.mul_le_mul ?_ (Nat.pow_le_pow_right pos (by decide))
  unfold coefficient
  omega

variable {G : Geometry} {K : Nat} {root s t : State} {as : List Act}

private theorem none_count {f : Negative.Event → Bool} (h : ∀ a ∈ as, f a.2 = false) :
    (as.map Prod.snd).countP f = 0 := by
  rw [List.countP_map,List.countP_eq_zero]
  intro a ha
  simp [Function.comp_apply,h a ha]

private theorem positive_only (base : PositiveBound K) (p : Along (Region root) s as t)
    (ok : OnlyS as) : Cost (K * root.1.length ^ 1) s t := by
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

variable {pool : List State}

theorem marked {s : State} {as : List Act} (claims : Structural G K) (good : Start root) (high : 6 ≤ G.mu root)
    (cover : Qwe.Rauzy.Assembly.Covers G K root pool) (p : Along (Outside G root) s as t) :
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
    Cost (Assembly.coefficient K * s.1.length ^ 3) s t := by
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
    Cubic (Assembly.coefficient K) := by
  intro s t as v d h p
  have eq := fill_tagged v
  have p' : Path (fill (contents s) (tagged s)) as t := by rwa [eq]
  obtain ⟨w,q,rfl⟩ := unfill_path (contents s) p'
  have vt : Valid (tagged s) := by simpa [Valid,tagged] using v
  have dt : Distinct (tagged s) := by
    apply (distinct_fill (contents s) _).mp
    rwa [fill_tagged v]
  have r := (labelled_bound claims vt dt ((irred_fill _ _).mp h) q ⟨s,v,rfl⟩).fill (contents s)
  rw [eq] at r
  simpa [tagged] using r

/-- Independent constants may be supplied for the different lemmas. -/
theorem proposition11_from_lemmas {G : Geometry}
    (small : ∃ k, G.Small k)
    (positive : ∃ k, PositiveBound k)
    (entry : ∃ k, G.Entry k)
    (connect : ∃ k, G.Connect k)
    (representatives : ∃ k, G.Representatives k)
    (noReturn : G.NoReturn) : ∃ C, Cubic C := by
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


theorem cubic_of_claims {C a b : Nat} {le : a ≤ b} (lin : LinearWalk C) (claims : Marked.Claims le) :
    ∃ k, Cubic k := by
  have geo := (Marked.geometry a b le).discharge claims.obligations
  have positive : PositiveBound (C+2) := by
    intro s t as v d i p o
    rw [Nat.pow_one]
    exact linear_cost lin v d p o
  exact proposition11_from_lemmas geo.small ⟨_,positive⟩ geo.entry
    geo.connect geo.representatives geo.noReturn

end Qwe.Rauzy.Appendix
