import Std

/-! Variant of §6.5. Spend one less power on positive blocks and
one more on the number of visits to the four-name neighborhood. -/
namespace Qwe.Rauzy.Wide

/-- One positive-only block and one retained negative step. -/
def block (K n : Nat) := K * n ^ 9 + 1

/-- A segment with at most 3n negative wins. -/
def interval (K n : Nat) := (3 * n + 1) * block K n

/-- The first leg to a representative includes its outward trip. -/
def firstLeg (K n : Nat) := interval K n + 1 + K * n

/-- An interior leg also includes a return trip and a boundary step. -/
def leg (K n : Nat) := (K * n + 1) + firstLeg K n

def suffix (K n : Nat) := (K * n^2 + 1) * leg K n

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
    interval K n ≤ 4 * (K + 1) * n ^ 10 := by
  have l : 3*n+1 ≤ 4 * n ^ 1 := by rw [Nat.pow_one]; omega
  have r : block K n ≤ (K + 1) * n ^ 9 := by
    unfold block
    rw [Nat.add_mul, Nat.one_mul]
    have := Nat.one_le_pow 9 n pos
    omega
  exact product l r

theorem total_le (K n : Nat) (pos : 0 < n) :
    whole K n ≤ coefficient K * n ^ 12 := by
  have low : K*n+1 ≤ (K+1) * n ^ 1 := by
    rw [Nat.pow_one,Nat.add_mul,Nat.one_mul]; omega
  have hi : leg K n ≤ 6 * (K + 1) * n ^ 10 := by
    have one := Nat.le_trans low
      (Nat.mul_le_mul_left (K + 1) (Nat.pow_le_pow_right pos (show 1 ≤ 10 by decide)))
    have four := interval_le K n pos
    rw [leg,firstLeg,Nat.mul_assoc]
    rw [Nat.mul_assoc] at four
    omega
  have many : K*n^2+1 ≤ (K+1) * n ^ 2 := by
    rw [Nat.add_mul,Nat.one_mul]; have := Nat.one_le_pow 2 n pos; omega
  have tail : suffix K n ≤ (K + 1) * (6 * (K + 1)) * n ^ 12 := product many hi
  have m := Nat.le_trans (interval_le K n pos)
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right pos (show 10 ≤ 12 by decide)))
  have u := Nat.le_trans low
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right pos (show 1 ≤ 12 by decide)))
  rw [Nat.mul_assoc] at m
  rw [whole,afterA,afterR,coefficient,Nat.add_mul ((K+1) * (6 * (K+1))),Nat.mul_assoc 11]
  omega

theorem small_le (K n : Nat) (pos : 0 < n) :
    K * n ^ 2 ≤ coefficient K * n ^ 12 := by
  refine Nat.mul_le_mul ?_ (Nat.pow_le_pow_right pos (by decide))
  unfold coefficient
  omega

end Qwe.Rauzy.Wide
