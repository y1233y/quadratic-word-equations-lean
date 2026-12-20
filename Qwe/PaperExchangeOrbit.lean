import Qwe.PaperExchangeCore

/-!
Certificates for the directed search on five names. Each index in an
orbit carries a numbered state and the indices of both successors.
Index 0 denotes the excluded move. Closure, exclusion of other class
representatives and explicit paths in both directions suffice to
certify the strong components on the extensions of P.
-/
namespace Qwe.PaperExchange

/-- Divide a vector into blocks of 16 entries, each of width w. -/
def cell (w : Nat) (data : Nat → Nat) (i : Nat) :=
  (data (i >>> 4) >>> (w * (i &&& 15))) &&& ((1 <<< w)-1)

structure Orbit where
  size : Nat
  data : Nat → Nat

def Orbit.get (o : Orbit) (i : Nat) := cell 64 o.data i
def Orbit.state (o : Orbit) (i : Nat) := o.get i >>> 20
def Orbit.next (o : Orbit) (i : Nat) (b : Bool) :=
  (o.get i >>> (if b then 10 else 0)) &&& 1023

structure Five where
  k : Nat
  labels : Nat
  roots : List Nat
  region : Nat → Orbit
  routes : Nat → List Bool × List Bool

def Five.c (g : Five) := board 5 g.k
def Five.label (g : Five) (e : Nat) := atPt g.labels e
def Five.state (g : Five) (e : Nat) := extension g.c [e]

def Orbit.checkNext (o : Orbit) (c : Board) (i : Nat) (b : Bool) :=
  let j := o.next i b
  decide (j ≤ o.size) && move c (o.state i) b == o.state j

def Orbit.testCell (o : Orbit) (c : Board) (bad : List Nat) (i : Nat) :=
  o.checkNext c i false && o.checkNext c i true && !(bad.contains (o.state i))

def Five.bad (g : Five) (r : Nat) :=
  ((g.roots.filter fun t => t != r).map g.state)

def Five.testOrbit (g : Five) (r : Nat) : Bool :=
  let o := g.region r
  g.state r != 0 && clear g.c [r] && g.label r != 0 &&
  o.state 0 == 0 && o.state o.size == g.state r &&
  (List.range (o.size+1)).all (o.testCell g.c (g.bad r))

def Five.testMember (g : Five) (e : Nat) : Bool :=
  if g.label e = 0 then g.state e == 0 else
  g.state e != 0 && g.roots.any fun r =>
    g.label e == g.label r && replay g.c (g.state e) (g.routes e).1 == g.state r &&
    replay g.c (g.state r) (g.routes e).2 == g.state e

def Five.sizes (g : Five) :=
  g.roots.map fun r => ((edges 5).filter fun e => g.label e == g.label r).length

def Five.cert (g : Five) :=
  g.roots.all g.testOrbit && (edges 5).all g.testMember &&
  g.roots.all fun r => g.roots.all fun t => g.label r != g.label t || r == t

def Five.Valid (g : Five) (e : Nat) := e ∈ edges 5 ∧ g.state e ≠ 0
def Five.Access (g : Five) (e f : Nat) := Path g.c (g.state e) (g.state f)

variable {g : Five} {e f r t : Nat}

theorem Five.separate (h : g.cert = true) (hr : r ∈ g.roots) (ht : t ∈ g.roots)
    (p : g.Access r t) : r = t := by
  have hr' := List.all_eq_true.mp (Bool.and_eq_true _ _ |>.mp
    (Bool.and_eq_true _ _ |>.mp h).1).1 r hr
  simp only [testOrbit, Bool.and_eq_true, beq_iff_eq] at hr'
  obtain ⟨⟨_,start⟩,closed⟩ := hr'
  let o := g.region r
  have cells (i : Nat) (hi : i ≤ o.size) := List.all_eq_true.mp closed i
    (List.mem_range.mpr (Nat.lt_succ_of_le hi))
  have stay {x y : Nat} (d : Path g.c x y) :
      ∀ i, i ≤ o.size → o.state i = x → ∃ j, j ≤ o.size ∧ o.state j = y := by
    induction d with
    | refl => exact fun i hi eq => ⟨i,hi,eq⟩
    | cons b mv ne _ ih =>
      intro i hi eq
      have ok := cells i hi
      simp only [Orbit.testCell, Orbit.checkNext, Bool.and_eq_true, decide_eq_true_eq,
        beq_iff_eq] at ok
      have next : o.next i b ≤ o.size ∧ move g.c (o.state i) b = o.state (o.next i b) := by
        cases b
        · exact ok.1.1
        · exact ok.1.2
      exact ih _ next.1 (next.2.symm.trans (by rw [eq,mv]))
  obtain ⟨j,hj,endpt⟩ := stay p o.size (Nat.le_refl _) start
  have forbid : ¬ (o.state j ∈ g.bad r) := by
    have ok := cells j hj
    simpa [o] using
      (Bool.and_eq_true _ _ |>.mp ok).2
  apply Classical.byContradiction
  intro ne
  apply forbid
  rw [endpt]
  exact List.mem_map.mpr ⟨t,List.mem_filter.mpr ⟨ht,by simp [Ne.symm ne]⟩,rfl⟩

theorem Five.trip (h : g.cert = true) (v : g.Valid e) :
    ∃ r ∈ g.roots, g.label e = g.label r ∧ g.Access e r ∧ g.Access r e ∧ clear g.c [r] = true := by
  have tests := Bool.and_eq_true _ _ |>.mp (Bool.and_eq_true _ _ |>.mp h).1
  have he := List.all_eq_true.mp tests.2 e v.1
  unfold testMember at he
  split at he
  · exact False.elim (v.2 (beq_iff_eq.mp he))
  obtain ⟨r,hr,p⟩ := List.any_eq_true.mp (Bool.and_eq_true _ _ |>.mp he).2
  have ok := List.all_eq_true.mp tests.1 r hr
  simp only [testOrbit, Bool.and_eq_true, bne_iff_ne] at ok
  simp only [Bool.and_eq_true, beq_iff_eq] at p
  exact ⟨r,hr,p.1.1,replay_sound p.1.2 ok.1.1.1.1.1,replay_sound p.2 v.2,ok.1.1.1.1.2⟩

/-- For extensions of P, even one-way access to another extension
is possible precisely when the computed component labels coincide. -/
theorem Five.component (h : g.cert = true) (v : g.Valid e) (w : g.Valid f) :
    g.Access e f ↔ g.label e = g.label f := by
  obtain ⟨r,hr,a,er,re,_⟩ := trip h v
  obtain ⟨t,ht,b,ft,tf,_⟩ := trip h w
  constructor
  · intro p
    have eq := separate h hr ht (re.trans (p.trans ft))
    rw [a,b,eq]
  · intro eq
    have u := List.all_eq_true.mp (Bool.and_eq_true _ _ |>.mp h).2 r hr
    have pair := List.all_eq_true.mp u t ht
    have e' : g.label r = g.label t := a.symm.trans (eq.trans b)
    have rt : r = t := by simpa [e'] using pair
    subst t
    exact er.trans tf

end Qwe.PaperExchange
