import Qwe.PaperInversionGraph
import Qwe.FirstEntry
import Qwe.SelectOrder

/-! A common initial segment of the two positive orders is an ideal
for either ordering. The first such segment admits no nonempty proper
ideal of its own. This formulation only depends on comparisons between
the retained names, even when other signs and orders change. -/
namespace Qwe.Rauzy.Return
open Select

def pos (s : State) (d : Bool) (x : Nat) := (row s d).idxOf x
def Positive (s : State) (x : Nat) := Negative.negative (forget s) x = false
def First (s : State) (K : Nat → Prop) (d : Bool) (x : Nat) :=
  ∀ i, K i → pos s d x < pos s d i

structure Solid (s : State) (K : Nat → Prop) : Prop where
  mem : ∀ i, K i → Mem s i
  positive : ∀ i, K i → Positive s i
  whole : ∀ A : Nat → Prop, (∃ i, K i ∧ A i) →
    (∀ d i j, K i → K j → A j → pos s d i < pos s d j → A i) → ∀ i, K i → A i

variable {s t : State} {x y i j : Nat} {d : Bool} {K : Nat → Prop}

theorem member (v : Valid s) (d : Bool) : i ∈ row s d ↔ Mem s i := by
  cases d
  · exact Iff.rfl
  · exact v.2.mem_iff.symm

theorem nodup (v : Valid s) (d : Bool) : (row s d).Nodup := by
  cases d
  · exact v.1
  · exact v.2.nodup v.1

theorem different (v : Valid s) (d : Bool) (mi : Mem s i) (mj : Mem s j)
    (ne : i ≠ j) : pos s d i ≠ pos s d j :=
  idx_ne ((member v d).mpr mi) ((member v d).mpr mj) ne

theorem pos_bool : posName s i = true ↔ Positive s i := by simp [posName,Positive]

private theorem take_iff {l : List Nat} {k : Nat} (nd : l.Nodup) (m : i ∈ l) :
    i ∈ l.take k ↔ l.idxOf i < k := by
  rw [List.mem_take_iff_getElem]
  constructor
  · rintro ⟨j,h,rfl⟩
    rw [nd.idxOf_getElem]; omega
  · intro p
    have lt := List.idxOf_lt_length_of_mem m
    exact ⟨_,by omega,List.getElem_idxOf lt⟩

private theorem down_take {l : List Nat} {k : Nat} (nd : l.Nodup)
    (mi : i ∈ l) (pi : Positive s i) (mj : j ∈ (l.filter (posName s)).take k)
    (lt : l.idxOf i < l.idxOf j) : i ∈ (l.filter (posName s)).take k := by
  have mj' := List.mem_of_mem_take mj
  have hh := List.Pairwise.filter (posName s) nd
  have ll := (Select.filter_lt (pos_bool.mpr pi) (List.mem_filter.mp mj').2 l).mpr lt
  exact (take_iff hh (List.mem_filter.mpr ⟨mi,pos_bool.mpr pi⟩)).mpr
    (Nat.lt_trans ll ((take_iff hh mj').mp mj))

theorem before_active (v : Valid s) (mi : Mem s i) (pi : Positive s i)
    (aj : Active s j) (lt : pos s d i < pos s d j) : Active s i := by
  refine ⟨aj.1,?_⟩
  intro k p e
  have h := aj.2 k p e
  cases d
  · exact down_take v.1 mi pi h lt
  · exact e.mem_iff.mpr
      (down_take (v.2.nodup v.1) (v.2.mem_iff.mp mi) pi (e.mem_iff.mp h) lt)

private theorem ideal_prefix {l : List Nat} (nd : l.Nodup) (A : Nat → Prop)
    (h : ∃ i ∈ l, A i) (down : ∀ i ∈ l, ∀ j ∈ l, A j → l.idxOf i < l.idxOf j → A i) :
    ∃ k, 0 < k ∧ k ≤ l.length ∧ ∀ i, i ∈ l.take k ↔ i ∈ l ∧ A i := by
  classical
  by_cases z : ∃ j ∈ l, ¬A j
  · let bad := fun i => decide (¬ A i)
    obtain ⟨j,mj,nj⟩ := z
    have lt := List.findIdx_lt_length_of_exists (p := bad) ⟨j,mj,decide_eq_true nj⟩
    have no : ¬A (l[l.findIdx bad]) := of_decide_eq_true (List.findIdx_getElem (w := lt))
    have ins (i) (mi : i ∈ l) (ai : A i) : i ∈ l.take (l.findIdx bad) := by
      apply (take_iff nd mi).mpr
      have neq : i ≠ l[l.findIdx bad] := fun eq => no (eq ▸ ai)
      have diff := idx_ne mi (List.getElem_mem lt) neq
      have ge := mt (down _ (List.getElem_mem lt) i mi ai) no
      rw [nd.idxOf_getElem] at diff ge
      omega
    obtain ⟨i,mi,ai⟩ := h
    have pre := (take_iff nd mi).mp (ins i mi ai)
    refine ⟨_,Nat.lt_of_le_of_lt (Nat.zero_le _) pre, Nat.le_of_lt lt, fun j => ⟨?_,fun h => ins j h.1 h.2⟩⟩
    intro hj
    have good := List.false_of_mem_take_findIdx hj
    exact ⟨List.mem_of_mem_take hj,by simpa [bad] using good⟩
  · obtain ⟨i,mi,_⟩ := h
    refine ⟨_,Nat.lt_of_le_of_lt (Nat.zero_le _) (List.idxOf_lt_length_of_mem mi),Nat.le_refl _,?_⟩
    intro j
    rw [List.take_length]
    exact ⟨fun hj => ⟨hj,Classical.byContradiction fun no => z ⟨j,hj,no⟩⟩, And.left⟩

theorem active_solid (v : Valid s) : Solid s (Active s) := by
  refine ⟨fun i h => (h.positive v).1,fun i h => (h.positive v).2,?_⟩
  intro A hit down i ai
  let Q := fun i => Active s i ∧ A i
  have key (d : Bool) :
      let l := (row s d).filter (posName s)
      ∃ k, 0 < k ∧ k ≤ l.length ∧ ∀ i, i ∈ l.take k ↔ Q i := by
    intro l
    have mem (i) (a : Active s i) : i ∈ l :=
      List.mem_filter.mpr ⟨(member v d).mpr (a.positive v).1,pos_bool.mpr (a.positive v).2⟩
    obtain ⟨a,h⟩ := hit
    have nd : l.Nodup := List.Pairwise.filter _ (nodup v d)
    have closed : ∀ i ∈ l, ∀ j ∈ l, Q j → l.idxOf i < l.idxOf j → Q i := by
      intro i hi j hj qj lt
      obtain ⟨mi,pi⟩ := List.mem_filter.mp hi
      have small : pos s d i < pos s d j :=
        (filter_lt pi (List.mem_filter.mp hj).2 _).mp lt
      have a := before_active v ((member v d).mp mi) (pos_bool.mp pi) qj.1 small
      exact ⟨a,down d i j a qj.1 qj.2 small⟩
    obtain ⟨k,p,q,hk⟩ := ideal_prefix nd Q ⟨a,mem a h.1,h⟩ closed
    exact ⟨k,p,q,fun j => (hk j).trans ⟨And.right, fun h => ⟨mem j h.1,h⟩⟩⟩
  obtain ⟨a,ha,la,ea⟩ := key false
  obtain ⟨b,_,lb,eb⟩ := key true
  have h : ((positiveOrder s s.1).take a).Perm ((positiveOrder s s.2).take b) :=
    (List.perm_ext_iff_of_nodup
      (List.Pairwise.take (List.Pairwise.filter _ v.1))
      (List.Pairwise.take (List.Pairwise.filter _ (v.2.nodup v.1)))).mpr
      (fun j => (ea j).trans (eb j).symm)
  have len := h.length_eq
  change a ≤ (positiveOrder s s.1).length at la
  change b ≤ (positiveOrder s s.2).length at lb
  rw [List.length_take,List.length_take,Nat.min_eq_left la,Nat.min_eq_left lb] at len
  subst b
  exact ((ea i).mp (ai.2 a ha h)).2

def Induced.Cross (t : State) (r : Bool) (x y : Nat) :=
  (pos t r x < pos t r y ∧ pos t (!r) y < pos t (!r) x) ∨
  (pos t r y < pos t r x ∧ pos t (!r) x < pos t (!r) y)

inductive InversionPath (s : State) (K : Nat → Prop) (d : Bool) (x : Nat) : Nat → Prop where
  | start : K x → InversionPath s K d x x
  | step {y z} : InversionPath s K d x y → K z → Induced.Cross s d y z →
      InversionPath s K d x z

/-- §§11.4 and 12. Restrict both rows to K. A common prefix would be
a proper nonempty ideal, so §5.2 gives inversion connectivity. We lift
each edge back to the original positions, keeping all vertices in K. -/
theorem Solid.connected (solid : Solid s K) (v : Valid s) (d : Bool)
    (hx : K x) (hy : K y) : InversionPath s K d x y := by
  classical
  let keep := fun i => decide (K i)
  let L := fun b => (row s b).filter keep
  have yes (i) (ki : K i) : keep i = true := decide_eq_true ki
  have mem (b i) : i ∈ L b ↔ K i :=
    ⟨fun h => of_decide_eq_true (List.mem_filter.mp h).2,
      fun ki => List.mem_filter.mpr ⟨(member v b).mpr (solid.mem i ki),yes i ki⟩⟩
  have nd (b) : (L b).Nodup := List.Pairwise.filter _ (nodup v b)
  have perm : (L d).Perm (L (!d)) :=
    (List.perm_ext_iff_of_nodup (nd d) (nd (!d))).mpr
      (fun i => (mem d i).trans (mem (!d) i).symm)
  have cmp (b i j) (ki : K i) (kj : K j) :
      (L b).idxOf i < (L b).idxOf j ↔ pos s b i < pos s b j :=
    filter_lt (yes i ki) (yes j kj) _
  have mx := (mem d x).mpr hx
  have gr := Signed.Blocks.inversion_graph (nd d) perm
  have con : Signed.Blocks.Connected (L d) (L (!d)) := by
    apply (gr.irreducible (List.ne_nil_of_mem mx)).mp
    intro k pk lk common
    let A := fun i => i ∈ (L d).take k
    have same (b i) : A i ↔ i ∈ (L b).take k := by
      rcases (show b = d ∨ b = !d by cases d <;> cases b <;> decide) with rfl|rfl
      · exact Iff.rfl
      · exact common.mem_iff
    have at0 : 0 < (L d).length := Nat.lt_trans pk lk
    have first := List.getElem_mem at0
    have hit : A ((L d)[0]) := (take_iff (nd d) first).mpr
      (by rw [(nd d).idxOf_getElem]; exact pk)
    have all := solid.whole A ⟨_,(mem d _).mp first,hit⟩ (by
      intro b i j ki kj hj lt
      apply (same b i).mpr
      exact (take_iff (nd b) ((mem b i).mpr ki)).mpr
        (Nat.lt_trans ((cmp b i j ki kj).mpr lt)
          ((take_iff (nd b) ((mem b j).mpr kj)).mp ((same b j).mp hj))))
    have last := List.getElem_mem lk
    have bad := (take_iff (nd d) last).mp (all _ ((mem d _).mp last))
    rw [(nd d).idxOf_getElem] at bad
    exact Nat.lt_irrefl _ bad
  have path := con x mx y ((mem d y).mpr hy)
  clear hy
  induction path with
  | refl => exact .start hx
  | @step a b p e m ih =>
    have ka := (mem d _).mp p.ends.2
    have kb := (mem d _).mp m
    apply InversionPath.step ih kb
    unfold Signed.Blocks.Edge at e
    rw [cmp d _ _ ka kb,cmp (!d) _ _ kb ka,cmp d _ _ kb ka,cmp (!d) _ _ ka kb] at e
    exact e

/-- Every vertex of the connected K is in a single positive component.
An inversion cannot cross the boundary of the first component. -/
theorem Solid.one_component (solid : Solid s K) (v : Valid s)
    (hx : K x) (hy : K y) (act : Active s x) : Active s y := by
  have path := solid.connected v false hx hy
  clear hy
  induction path with
  | start => exact act
  | step _ live edge ih =>
    rcases edge with h|h
    · exact before_active v (solid.mem _ live) (solid.positive _ live) ih h.2
    · exact before_active v (solid.mem _ live) (solid.positive _ live) ih h.1

theorem Solid.before (solid : Solid s K) (v : Valid s) (act : Active s x)
    (miss : ∃ i, K i ∧ ¬ Active s i) (d : Bool) : First s K d x := by
  have apart : ∀ j, K j → ¬Active s j := by
    intro j kj aj
    obtain ⟨i,ki,no⟩ := miss
    exact no (solid.one_component v kj ki aj)
  intro i ki
  have mi := solid.mem i ki
  have ne : i ≠ x := fun eq => apart i ki (eq.symm ▸ act)
  have ni := different v d mi (act.positive v).1 ne
  have nl : ¬pos s d i < pos s d x :=
    fun lt => apart i ki (before_active v mi (solid.positive i ki) act lt)
  omega

end Qwe.Rauzy.Return
