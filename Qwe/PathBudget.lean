import Qwe.Unpack
import Qwe.SignedRename
import Qwe.SignedCompletion
import Qwe.PotentialPrefix

namespace Qwe.Rauzy

variable {s t u : State} {as : List Act} {a : Act}
  {m : Signed.Eqn} {sys : Signed.Sys} {k n C : Nat}

theorem Cost.derive (c : Cost k s t) (v : Valid s)
    (ord : (names s.1).Perm (names t.1)) (bal : Signed.Balanced (unpack s m :: sys)) :
    ∃ l, Signed.Derivation (unpack s m :: sys) (unpack t m :: sys) l ∧ l ≤ k := by
  obtain ⟨as,u,p,e,le⟩ := c
  have h := e.derive (p.valid v) (p.order.1.symm.trans ord) (p.balanced bal)
  exact ⟨_,(p.derive bal).trans h,le⟩

def front (s : State) (k : Nat) : State := (s.1.take k,s.2.take k)
def rest (s : State) (k : Nat) (m : Signed.Eqn) : Signed.Eqn :=
  (pack (s.1.drop k) ++ m.1,pack (s.2.drop k) ++ m.2)

theorem front_unpack (s : State) (k : Nat) (m : Signed.Eqn) :
    unpack (front s k) (rest s k m) = unpack s m := by
  simp only [front,unpack,rest,←List.append_assoc,←pack_append,List.take_append_drop]

theorem front_valid (v : Valid s) (cm : Signed.Common (names s.1) (names s.2) k) :
    Valid (front s k) := by
  simp only [Valid,front,names,List.map_take]
  exact ⟨v.1.take,cm⟩

theorem front_distinct (ds : Distinct s) (hk : 0 < k) : Distinct (front s k) := by
  obtain ⟨x,y,r,z,hr,hz,d⟩ := ds
  change names s.1 = _ at hr
  change names s.2 = _ at hz
  cases k with
  | zero => omega
  | succ k =>
    refine ⟨x,y,r.take k,z.take k,?_,?_,d⟩ <;>
      simp only [forget,strip,front,show ∀ r : Row, names (r.take (k+1)) =
        (names r).take (k+1) by intros; simp [names],hr,hz,List.take_succ_cons]

theorem front_irred (min : ∀ j, 0 < j → j < k →
    ¬ Signed.Common (names t.1) (names t.2) j) : Irred (front t k) := by
  intro j hj le
  have jk : j < k := Nat.lt_of_lt_of_le le (List.length_take_le ..)
  simpa only [Signed.Common,front,names,List.map_take,List.take_take,Nat.min_eq_left (Nat.le_of_lt jk),
    Nat.min_eq_right (Nat.le_of_lt jk)] using min j hj jk

def fuel (s : State) := Signed.prefixPotential (names s.1) (names s.2)

theorem Path.keeps (p : Path s as t) (v : Valid s) (k : Nat)
    (cm : Signed.Common (names s.1) (names s.2) k) :
    Signed.Common (names t.1) (names t.2) k := by
  by_cases zero : k = 0
  · simp [zero,Signed.Common]
  induction p with
  | nil => exact cm
  | cons m _ ih => exact ih (m.valid v) (m.common v (by omega) cm)

theorem Path.fuel_le (p : Path s as t) (v : Valid s) : fuel t ≤ fuel s :=
  Signed.prefixPotential_mono p.order.1.length_eq (p.keeps v)

theorem Move.fuel_lt (m : Move s a t) (v : Valid s) (le : k ≤ s.1.length)
    (lost : ¬Signed.Common (names s.1) (names s.2) k)
    (gain : Signed.Common (names t.1) (names t.2) k) : fuel t < fuel s :=
  Signed.prefixPotential_strict m.1.order.1.length_eq ((Path.cons m (.nil _)).keeps v)
    (by simpa [names] using le) lost gain

private theorem minimum (P : Nat → Prop) (n : Nat) (h : 0 < n) (p : P n) :
    ∃ k, 0 < k ∧ k ≤ n ∧ P k ∧ ∀ j, 0 < j → j < k → ¬P j := by
  by_cases ex : ∃ i, 0 < i ∧ i < n ∧ P i
  · obtain ⟨i,pos,lt,hp⟩ := ex
    obtain ⟨k,hk,hi,hq,min⟩ := minimum P i pos hp
    exact ⟨k,hk,by omega,hq,min⟩
  · exact ⟨n,h,Nat.le_refl _,p,fun i a b c => ex ⟨i,a,b,c⟩⟩
termination_by n

theorem first_component (v : Valid s) (d : Distinct s) :
    ∃ k, 0 < k ∧ k ≤ s.1.length ∧ Signed.Common (names s.1) (names s.2) k ∧
      ∀ j, 0 < j → j < k → ¬Signed.Common (names s.1) (names s.2) j := by
  obtain ⟨x,y,r,z,e,_,_⟩ := d
  change names s.1 = _ at e
  apply minimum
  · have := congrArg List.length e
    simp [names] at this
    omega
  · have len : (names s.1).length = s.1.length := List.length_map _
    have len' := v.2.length_eq.symm.trans len
    rw [Signed.Common,List.take_of_length_le (Nat.le_of_eq len),List.take_of_length_le (Nat.le_of_eq len')]
    exact v.2

theorem restricted_budget (prop : Proposition11 C) (v : Valid s) (d : Distinct s)
    (hk : 0 < k) (cm : Signed.Common (names s.1) (names s.2) k)
    (p : Path (front s k) as (front t k)) (i : Irred (front t k))
    (restEq : rest s k m = rest t k m) (bal : Signed.Balanced (unpack s m :: sys)) :
    ∃ l, Signed.Derivation (unpack s m :: sys) (unpack t m :: sys) l ∧ l ≤ C * s.1.length^12 := by
  have vf := front_valid v cm
  have c := prop vf (front_distinct d hk) i p
  rw [←front_unpack s k m] at bal
  obtain ⟨l,der,cap⟩ := c.derive vf p.order.1 bal
  rw [front_unpack,restEq,front_unpack] at der
  exact ⟨l,der,Nat.le_trans cap (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
      (by simp [front,Nat.min_le_right]) 12))⟩
end Qwe.Rauzy
