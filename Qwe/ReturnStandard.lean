import Qwe.ReturnRotate

/-! Standard form by maximizing the sum of the two opposite
head positions restricted to K.
Only admissible cuts at active variables are used. At a local maximum,
the rectangle bounded by the two heads is a nonempty ideal in K. -/
namespace Qwe.Rauzy.Return
open Select
variable {s t : State} {d : Bool} {x i j k : Nat}

def BothHeads (s : State) := ∀ d, Active s (head s d)
structure Standard (s : State) : Prop where
  ok : Proper s
  live : BothHeads s
  last : ∀ d i, Active s i → pos s d i ≤ pos s d (head s (!d))

/-- Only members of the first positive component are counted.
The order of this auxiliary list is immaterial. -/
noncomputable def preceding (s : State) (d : Bool) (x : Nat) : List Nat := by
  classical
  exact (names s.1).filter fun i => decide (Active s i ∧ pos s d i < pos s d x)

theorem mem_preceding (p : Proper s) :
    i ∈ preceding s d x ↔ Active s i ∧ pos s d i < pos s d x := by
  simp only [preceding,List.mem_filter,decide_eq_true_eq]
  exact ⟨And.right,fun h => ⟨(h.1.positive p.1).1,h⟩⟩

theorem unique_preceding (p : Proper s) : (preceding s d x).Nodup :=
  List.Pairwise.filter _ p.1.1

noncomputable def place (s : State) (d : Bool) (x : Nat) :=
  (preceding s d x).length

noncomputable def score (s : State) :=
  place s false (head s true) + place s true (head s false)

theorem score_eq (s : State) (d : Bool) :
    score s = place s d (head s (!d)) + place s (!d) (head s d) := by
  cases d
  · rfl
  · exact Nat.add_comm _ _

theorem place_bound (s : State) (d : Bool) (x : Nat) : place s d x ≤ s.1.length := by
  unfold place preceding
  exact Nat.le_trans (List.length_filter_le _ _) (by simp [names])

theorem score_le (_p : Proper s) : score s ≤ 2*s.1.length := by
  rw [Nat.two_mul]
  exact Nat.add_le_add (place_bound _ _ _) (place_bound _ _ _)

/-- Cutting before an active name moves only whole gaps. The set of
members of K preceding the winner therefore stays fixed on side d. -/
theorem Cut.place_hit (h : Cut s t d k x) (p : Proper s) :
    place s d x = place t d x := by
  apply List.Perm.length_eq
  apply (List.perm_ext_iff_of_nodup (unique_preceding p) (unique_preceding h.wt)).mpr
  intro i
  rw [mem_preceding p,mem_preceding h.wt,h.active p]
  apply and_congr_right
  intro _
  exact ⟨h.within i,fun lt => Nat.lt_of_not_ge (fun le => by
    rw [h.hit,h.equal i le] at lt
    omega)⟩

/-- On the unchanged side the new opposite head has gained at least
the former opposite head among its predecessors in K. -/
theorem Cut.place_gain (h : Cut s t d k x) (p : Proper s)
    (ai : Active s i) (lt : pos s (!d) i < pos s (!d) k) :
    place s (!d) i < place t (!d) k := by
  have nd : (i :: preceding s (!d) i).Nodup := List.nodup_cons.mpr
    ⟨fun hit => Nat.lt_irrefl _ ((mem_preceding p).mp hit).2,unique_preceding p⟩
  apply List.Nodup.length_le_of_subset nd
  intro u hit
  rw [mem_preceding h.wt,←h.active p,h.stable,h.stable]
  rcases List.mem_cons.mp hit with rfl|old
  · exact ⟨ai,lt⟩
  obtain ⟨au,ui⟩ := (mem_preceding p).mp old
  exact ⟨au,Nat.lt_trans ui lt⟩

def Across (s : State) (d : Bool) (i : Nat) :=
  Active s i ∧ pos s d i < pos s d (head s (!d)) ∧ pos s (!d) (head s d) < pos s (!d) i

theorem maximal (p : Proper s) (both : BothHeads s) (no : ¬ ∃ d i, Across s d i) :
    Standard s := by
  let A := fun i => ∀ d : Bool, pos s d i ≤ pos s d (head s (!d))
  have start : A (head s false) := by
    intro d
    cases d
    · rw [head_zero]; omega
    · exact Nat.le_refl _
  have down : ∀ d i j, Active s i → Active s j → A j → pos s d i < pos s d j → A i := by
    intro d i j hi _ hj lt b
    have less := Nat.lt_of_lt_of_le lt (hj d)
    rcases nondist d b with rfl|rfl
    · exact Nat.le_of_lt less
    · rw [Bool.not_not]
      exact Nat.le_of_not_lt fun h => no ⟨d,i,hi,less,h⟩
  exact ⟨p,both,fun d i hi =>
    (active_solid p.1).whole A ⟨_,both false,start⟩ down i hi d⟩

theorem Cut.both (h : Cut s t d k x) (p : Proper s) : BothHeads t := by
  intro b
  rcases nondist d b with rfl|rfl
  · rw [h.cut]; exact (h.active p).mp h.hk
  · rw [h.same]; exact (h.active p).mp h.hx

theorem improve (p : Proper s) (both : BothHeads s) (a : Across s d k) :
    ∃ t, Cut s t d k (head s (!d)) ∧ score s < score t := by
  obtain ⟨t,h⟩ := rotate p a.1 (both (!d)) rfl a.2.1
  refine ⟨t,h,?_⟩
  rw [score_eq s d,score_eq t d,h.same,←h.place_hit p,h.cut]
  exact Nat.add_lt_add_left (h.place_gain p (both d) a.2.2) _

/-- A sequence of partial rotations with both heads positive. -/
inductive Chain : State → State → Prop where
  | stop {s : State} : Standard s → Chain s s
  | more {s t u : State} {d : Bool} {x k : Nat} : Proper s → BothHeads s → Cut s t d k x → Chain t u → Chain s u

theorem Chain.result {u : State} (p : Chain s u) : Standard u := by
  induction p with
  | stop h => exact h
  | more _ _ _ _ ih => exact ih

private theorem seek {s : State} (n : Nat) (p : Proper s) (both : BothHeads s) (cap : 2*s.1.length ≤ score s + n) :
    ∃ t, Chain s t ∧ Plus.ExactCost n s t ∧ Plus.ExactCost n t s := by
  by_cases yes : ∃ d i, Across s d i
  · obtain ⟨d,i,hi⟩ := yes
    obtain ⟨z,h,inc⟩ := improve p both hi
    have len : s.1.length = z.1.length := by
      obtain ⟨_,path,_⟩ := h.go
      exact path.length
    have le := score_le h.wt
    have less : n-1 < n := by omega
    obtain ⟨t,r,go,back⟩ := seek (n-1) h.wt (h.both p) (by omega)
    exact ⟨_,.more p both h r,(h.go.trans go).mono (by omega),
      (back.trans h.back).mono (by omega)⟩
  · have same : Plus.ExactCost n s s := ⟨[],.nil _,by simp [OnlyS],Nat.zero_le _⟩
    exact ⟨_,.stop (maximal p both yes),same,same⟩
termination_by n

/-- The head x cannot be first on K in both rows. -/
theorem rotation_exists (p : Proper s) (both : Active s (head s (!d)))
    (two : ∃ i, Active s i ∧ i ≠ head s (!d)) :
    ∃ k, Active s k ∧ pos s d k < pos s d (head s (!d)) := by
  apply Classical.byContradiction
  intro no
  obtain ⟨i,hi,ne⟩ := two
  apply ne
  apply (active_solid p.1).whole (fun j => j = head s (!d)) ⟨_,both,rfl⟩ _ _ hi
  rintro b j _ hj _ rfl lt
  rcases nondist d b with rfl|rfl
  · exact False.elim (no ⟨j,hj,lt⟩)
  · rw [head_zero] at lt
    omega

/-- Cut immediately after the initial string of negative names. When
the head is already positive, that string is empty. -/
theorem first_rotation (p : Proper s) (both : Active s (head s (!d)))
    (two : ∃ i, Active s i ∧ i ≠ head s (!d)) :
    ∃ k, Active s k ∧ pos s d k < pos s d (head s (!d)) ∧
      ∀ i, Mem s i → pos s d i < pos s d k → Neg s i := by
  obtain ⟨k,hk,lt⟩ := rotation_exists p both two
  suffices ∀ n k, Active s k → pos s d k < pos s d (head s (!d)) → pos s d k = n →
      ∃ k, Active s k ∧ pos s d k < pos s d (head s (!d)) ∧
        ∀ i, Mem s i → pos s d i < pos s d k → Neg s i from this _ _ hk lt rfl
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro k ak low eq
    by_cases earlier : ∃ i, Active s i ∧ pos s d i < pos s d k
    · obtain ⟨i,ai,b⟩ := earlier
      exact ih (pos s d i) (by omega) i ai (by omega) rfl
    refine ⟨k,ak,low,fun i mi b => ?_⟩
    cases e : Negative.negative (forget s) i
    · exact False.elim (earlier ⟨_,before_active p.1 mi e ak b,b⟩)
    · exact e

structure Standardized (s t : State) (d : Bool) : Prop where
  initial : ∃ k x w, Cut s w d k x ∧ Chain w t ∧
    ∀ i, Mem s i → pos s d i < pos s d k → Neg s i
  go : Cost (3*s.1.length) s t
  back : Cost (3*s.1.length) t s

theorem Standardized.steps (h : Standardized s t d) : ∃ k x w, Cut s w d k x ∧ Chain w t := by
  obtain ⟨_,_,_,c,l,_⟩ := h.initial
  exact ⟨_,_,_,c,l⟩

theorem Standardized.result (h : Standardized s t d) : Standard t := by
  obtain ⟨_,_,_,_,r⟩ := h.steps
  exact r.result

theorem normalize (p : Proper s) (both : Active s (head s (!d)))
    (two : ∃ i, Active s i ∧ i ≠ head s (!d)) : ∃ t, Standardized s t d := by
  obtain ⟨k,hk,lt,onlyNeg⟩ := first_rotation p both two
  obtain ⟨u,h⟩ := rotate p hk both rfl lt
  have len : s.1.length = u.1.length := by
    obtain ⟨_,path,_⟩ := h.go
    exact path.length
  have size : 0 < s.1.length := by
    have l := List.idxOf_lt_length_of_mem (x_mem p)
    simp only [names,List.length_map] at l; omega
  obtain ⟨t,r,go,back⟩ := seek (2*s.1.length) h.wt (h.both p) (by omega)
  exact ⟨_,⟨_,_,_,h,r,onlyNeg⟩,(h.go.trans go).cost.mono (by omega),
    (back.trans h.back).cost.mono (by omega)⟩

end Qwe.Rauzy.Return
