import Qwe.PaperExchangeCore

/-! Appendix A.1. The numbered move operates on four-bit fields.
Below we derive its action on individual points, without enumerating
the possible matchings. -/
namespace Qwe.PaperExchange.Fields

theorem low {x : Nat} (l : Nat) (h : x < 16) : lo (16*l+x) = x := by
  change (16*l+x) &&& (2^4-1) = x
  rw [Nat.and_two_pow_sub_one_eq_mod]
  omega

theorem high {x : Nat} (l : Nat) (h : x < 16) : hi (16*l+x) = l := by
  rw [hi,Nat.shiftRight_eq_div_pow]; omega

theorem at_zero (l : Nat) : atPt l 0 = lo l := by simp [atPt,lo]

theorem field_xor (l r i : Nat) : atPt (l ^^^ r) i = atPt l i ^^^ atPt r i := by
  simp only [atPt,Nat.shiftRight_xor_distrib,Nat.and_xor_distrib_right]

private theorem clear {v i : Nat} (h : v < 16) (i4 : 4 ≤ i) :
    v.testBit i = false :=
  Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (show v < 2^4 from h)
    (Nat.pow_le_pow_right (by decide) i4))

private theorem single {v : Nat} (h : v < 16) (p i : Nat) :
    atPt (v <<< (4*p)) i = if i=p then v else 0 := by
  split
  · subst i
    apply Nat.eq_of_testBit_eq
    intro j
    rw [atPt,Nat.testBit_and,Nat.testBit_shiftRight,Nat.testBit_shiftLeft]
    by_cases hj : j < 4
    · have lj : (15 : Nat).testBit j = true := by
        have : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
        rcases this with rfl|rfl|rfl|rfl <;> decide
      simp [lj]
    · simp [clear h (i := j) (by omega)]
  · rename_i ne
    apply Nat.eq_of_testBit_eq
    intro j
    rw [atPt,Nat.testBit_and,Nat.testBit_shiftRight,Nat.testBit_shiftLeft,Nat.zero_testBit]
    by_cases hj : 4 ≤ j
    · simp [clear (v := 15) (by decide) hj]
    by_cases hp : 4*p ≤ 4*i+j
    · simp [clear h (i := 4*i+j-4*p) (by omega)]
    · simp [show ¬4*i+j ≥ 4*p from hp]

theorem field_pair {x y : Nat} (hx : x < 16) (hy : y < 16) (i : Nat) :
    atPt (pair x y) i = ((if i=y then x else 0) ||| (if i=x then y else 0)) := by
  rw [pair,← single hx y i,← single hy x i]
  simp only [atPt,Nat.shiftRight_or_distrib,Nat.and_or_distrib_right]

def switch (l a b h : Nat) := l ^^^ pair 0 b ^^^ pair a h ^^^ pair 0 a ^^^ pair b h

theorem switch_spec {l a b h : Nat} (ha : a < 16) (hb : b < 16) (hh : h < 16)
    (az : a ≠ 0) (bz : b ≠ 0) (hz : h ≠ 0) (ab : a ≠ b) (ah : a ≠ h) (bh : b ≠ h)
    (z : atPt l 0 = b) (xa : atPt l a = h) (xb : atPt l b = 0) (xh : atPt l h = a)
    (i : Nat) :
    atPt (switch l a b h) i =
      if i=0 then a else if i=a then 0 else if i=b then h else if i=h then b else atPt l i := by
  simp only [switch,field_xor,field_pair ha hh,field_pair hb hh,
    field_pair (by decide : 0 < 16) ha,field_pair (by decide : 0 < 16) hb]
  by_cases e : i = 0
  · subst i; simp [z,Ne.symm az,Ne.symm bz,Ne.symm hz]
  by_cases f : i = a
  · subst i; simp [xa,az,ab,ah]
  by_cases g : i = b
  · subst i; simp [xb,bz,Ne.symm ab,bh]
  by_cases k : i = h
  · subst i; simp [xh,hz,Ne.symm ah,Ne.symm bh]
  simp [e,f,g,k]

end Qwe.PaperExchange.Fields
