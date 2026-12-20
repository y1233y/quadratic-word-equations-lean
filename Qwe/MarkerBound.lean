import Qwe.MarkerCost
import Qwe.RoundTrip

/-! §13.3. The number of visits to new strongly connected components
is bounded by a finite count on the contracted pair, independent of the
number of markers. -/
namespace Qwe.Rauzy.Markers

variable {F : Expand} {s t u r : State} {A B C : Lists} {n k m L : Nat}

theorem Observed.append (p : Observed F n s A t B) (q : Observed F n t B u C) :
    Observed F n s A u C := by
  induction p with
  | nil => exact q
  | cons a b c _ ih => exact .cons a b c (ih q)

/-- Separate the first edge which cannot be reversed by any path.
No reverse run is used in the resulting shortening. -/
private theorem split (p : Observed F n s A t B) (back : Reach s r) :
    Reach t r ∨ ∃ u w C D a, Observed F n s A u C ∧ Reach u r ∧ Move u a w ∧
      Batch u a C D ∧ Cost n (F u C) (F w D) ∧ ¬Reach w r ∧ Observed F n w D t B := by
  induction p with
  | nil => exact .inl back
  | @cons s t u A B C a m g z tail ih =>
    by_cases ret : Reach t r
    · rcases ih ret with e | ⟨x,y,X,Y,b,pre,rev,h,k,c,d,p⟩
      · exact .inl e
      · exact .inr ⟨x,y,X,Y,b,.cons m g z pre,rev,h,k,c,d,p⟩
    · exact .inr ⟨s,t,A,B,a,.nil,back,m,g,z,ret,tail⟩

def unitCost (L : Nat) := 130 * (L + 3)

private theorem many_le {l : List Nat} (size : l.length ≤ 10)
    (sm : SmallSize.bound k ≤ L) (amount : m ≤ n) (pos : 0 < n) :
    m * fee l m * paid k + SmallSize.bound k + n ≤ unitCost L * n^2 := by
  have w : width l ≤ 20 := by unfold width; omega
  have cap : fee l m ≤ n * 62 := by
    have := Nat.mul_le_mul amount (show width l + 1 ≤ 21 by omega)
    unfold fee transferFee
    omega
  have mul := Nat.mul_le_mul amount cap
  rw [←Nat.mul_assoc,←Nat.pow_two] at mul
  have big := Nat.mul_le_mul mul (show paid k ≤ 2*L+3 by unfold paid; omega)
  rw [Nat.mul_assoc (n^2),Nat.mul_comm (n^2)] at big
  have n2 : n ≤ n^2 := by rw [Nat.pow_two]; exact Nat.le_mul_of_pos_left n pos
  have extra : SmallSize.bound k ≤ L * n^2 := Nat.le_trans sm (Nat.le_mul_of_pos_right _ (Nat.lt_of_lt_of_le pos n2))
  calc
    _ ≤ 62 * (2*L+3) * n^2 + L * n^2 + 1 * n^2 :=
      Nat.add_le_add (Nat.add_le_add big extra) (by simpa using n2)
    _ ≤ _ := by
      rw [←Nat.add_mul,←Nat.add_mul]
      exact Nat.mul_le_mul_right _ (by unfold unitCost; omega)

private theorem single_le (sm : SmallSize.bound k ≤ L) (amount : m ≤ n) (pos : 0 < n) :
    (m+1) * (SmallSize.bound k + n) + n ≤ unitCost L * n^2 := by
  have h : SmallSize.bound k + n ≤ (L+1)*n := by
    rw [Nat.add_mul, Nat.one_mul]
    exact Nat.add_le_add_right (Nat.le_trans sm (Nat.le_mul_of_pos_right _ pos)) _
  have big := Nat.mul_le_mul (show m + 1 ≤ 2*n by omega) h
  rw [Nat.mul_mul_mul_comm, ←Nat.pow_two] at big
  have n2 : n ≤ 1 * n^2 := by
    rw [Nat.one_mul,Nat.pow_two]; exact Nat.le_mul_of_pos_left n pos
  apply Nat.le_trans (Nat.add_le_add big n2)
  rw [←Nat.add_mul]
  exact Nat.mul_le_mul_right _ (by unfold unitCost; omega)

theorem Observed.component (p : Observed F n s A t B) (l : Lift F) (back : Reach t s)
    (v : Proper s) (it : Irred t) (ok : Clean (names s.1) A) (size : s.1.length ≤ 10)
    (amount : mass (names s.1) A ≤ n) (pos : 0 < n) (sm : SmallSize.bound s.1.length ≤ L) :
    ∃ j, Cost j (F s A) (F t B) ∧ j + n ≤ unitCost L * n^2 := by
  by_cases multi : Multiple (Edges s)
  · exact ⟨_,p.many l back v it ok multi,many_le (by simpa [names]) sm amount pos⟩
  · exact ⟨_,p.single l back v ok multi,single_le sm amount pos⟩


private theorem visit {s : State} {A : Lists} (p : Observed F n s A t B) (l : Lift F) (v : Proper s) (it : Irred t)
    (ok : Clean (names s.1) A) (size : s.1.length ≤ 10) (amount : mass (names s.1) A ≤ n)
    (pos : 0 < n) (sm : SmallSize.bound s.1.length ≤ L)
    (pool : List State) (cov : ∀ x, Reach s x → x ∈ pool) :
    Cost (pool.length * (unitCost L * n^2)) (F s A) (F t B) := by
  have source := cov s (.refl _)
  have positive := List.length_pos_of_mem source
  rcases split p (.refl s) with back | ⟨u,w,C,D,a,pre,rev,h,k,c,no,post⟩
  · obtain ⟨j,short,le⟩ := p.component l back v it ok size amount pos sm
    exact short.mono (Nat.le_trans (by omega : j ≤ unitCost L * n^2)
      (Nat.le_mul_of_pos_left _ positive))
  · have uok := pre.reach.proper v (rev.irred (pre.reach.valid v.1) v.2.2)
    have wv := h.valid uok.1
    have wok : Proper w := ⟨wv,h.distinct,post.reach.irred wv it⟩
    obtain ⟨j,short,le⟩ := pre.component l rev v uok.2.2 ok size amount pos sm
    have reached : Observed F n s A w D := pre.append (.cons h k c .nil)
    obtain ⟨clean,eq⟩ := reached.trace.control v.1 v.2.1 ok
    have len := reached.reach.len
    have cov' : ∀ x, Reach w x → x ∈ pool.erase s := by
      intro x path
      have ne : x ≠ s := fun eq => no (eq ▸ path)
      exact (List.mem_erase_of_ne ne).mpr (cov _ (reached.reach.trans path))
    have next := visit post l wok it clean (by rw [←len]; exact size)
      (by rw [←eq]; exact amount) pos (by rw [←len]; exact sm) (pool.erase s) cov'
    apply ((short.trans c).trans next).mono
    have count : pool.length = (pool.erase s).length + 1 := by
      rw [List.length_erase_of_mem source]; omega
    conv => rhs; rw [count, Nat.succ_mul,Nat.add_comm]
    exact Nat.add_le_add_right le _
termination_by pool.length
decreasing_by rw [List.length_erase_of_mem source]; omega

def coefficient := Round.bound 10 * unitCost (SmallSize.bound 10)

private theorem count_le (size : k ≤ 10) : Round.bound k ≤ Round.bound 10 := by
  have base := Nat.mul_le_mul size (Nat.mul_le_mul_right 2 (Nat.mul_le_mul_left 4 size))
  exact Nat.le_trans (Nat.pow_le_pow_left base (k+k))
    (Nat.pow_le_pow_right (by decide) (Nat.add_le_add size size))

theorem Observed.shorten (p : Observed F n s A t B) (l : Lift F) (v : Proper s) (it : Irred t)
    (ok : Clean (names s.1) A) (size : s.1.length ≤ 10) (amount : mass (names s.1) A ≤ n)
    (pos : 0 < n) : Cost (coefficient * n^2) (F s A) (F t B) := by
  have h := visit p l v it ok size amount pos (SmallSize.bound_mono size) (Round.ambient s)
    (by rintro x ⟨_,q⟩; exact Round.covers v.1 q)
  rw [Round.count v.1,←Nat.mul_assoc] at h
  exact h.mono (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (count_le size)))

end Qwe.Rauzy.Markers
