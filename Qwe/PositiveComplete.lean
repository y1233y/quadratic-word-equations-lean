import Qwe.PositiveHops
import Qwe.Positive

/-! A direct bound on the directed diameter for plain irreducible
pairs. In particular the special case of the Day–Manea bound required
by the positive-block argument now has a proof with C = 1. -/
namespace Qwe.Rauzy
namespace Plain

theorem diameter_le {n : Nat} (hn : 0 < n) : diameter n ≤ 629 * n^5 := by
  have cube := Nat.pow_le_pow_left (show n+1 ≤ 2*n by omega) 3
  rw [Nat.mul_pow] at cube
  have cap : capacity n ≤ 16 * n^4 := by
    refine Nat.le_trans (Nat.mul_le_mul_left n (Nat.mul_le_mul_right 2 cube)) ?_
    rw [show (4:Nat) = 3 + 1 from rfl,Nat.pow_succ n 3,show (2:Nat)^3 = 8 from rfl,
      show (16:Nat) = 2 * 8 from rfl]
    exact Nat.le_of_eq (by ac_rfl)
  have pos := Nat.pow_pos (n := 4) hn
  have left : capacity n + 1 ≤ 17 * n^4 := by omega
  have right : 18*n+1+18*n ≤ 37*n := by omega
  refine Nat.le_trans (Nat.mul_le_mul left right) (Nat.le_of_eq ?_)
  rw [show (5:Nat) = 4 + 1 from rfl,Nat.pow_succ n 4,show (629:Nat) = 17*37 from rfl]
  ac_rfl

/-- Here n counts a single row. The cost counts individual elementary
extensions, with the same variable names at the endpoint. -/
theorem equal_six {u v : Row} {k : Nat} {f : Eqn} (h : Basic u v)
    (ns : NoSplit u v) (size : 2 ≤ u.length) (path : EqualSteps k (plainEq u v) f) :
    ∃ j ≤ 629 * u.length^6, EqualSteps j (plainEq u v) f := by
  obtain ⟨w,z,rfl,p⟩ := walk_of_equal h path
  obtain ⟨j,le,d⟩ := (shorten h ns size p).slides h
  refine ⟨j,Nat.le_trans le ?_,d.forward h.nodup h.perm⟩
  rw [show (6:Nat) = 5 + 1 by rfl,Nat.pow_succ,←Nat.mul_assoc]
  exact Nat.mul_le_mul_right _ (diameter_le (by omega))

theorem dayManea : DayManea 1 := by
  intro u v size nd perm ns f k path
  obtain ⟨j,le,d⟩ := equal_six ⟨nd,perm⟩ ns size path
  refine ⟨j,Nat.le_trans le ?_,d⟩
  have ge : Qwe.size (plainEq u v) = 2 * u.length := by
    simp [plainEq,Qwe.size,perm.length_eq,Nat.two_mul]
  rw [ge,Nat.one_mul,Nat.mul_pow]
  exact Nat.mul_le_mul (by decide) (Nat.pow_le_pow_right (by omega) (by decide))

end Plain

variable {s t : State} {as : List Act}

/-- Lemma 22 without the external bound as a premise. -/
theorem positive_exact_unconditional (v : Valid s) (d : Distinct s)
    (all : AllPos s) (p : Path s as t) :
    ∃ bs, Path s bs t ∧ OnlyS bs ∧ runs bs ≤ (2 * s.1.length)^10 := by
  simpa only [Nat.one_mul] using positive_exact Plain.dayManea v d all p

/-- Lemma 17(2), including the two potentially incomplete runs. -/
theorem onlyS_exact_unconditional (v : Valid s) (p : Path s as t) (o : OnlyS as) :
    ∃ bs, Path s bs t ∧ OnlyS bs ∧ runs bs ≤ (2 * s.1.length)^10 + 2 := by
  simpa only [Nat.one_mul] using onlyS_exact Plain.dayManea v p o

end Qwe.Rauzy
