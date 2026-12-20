import Qwe.PaperLinearExpand

/-! Appendix B.8, conditional on the two-representative proposition
on large contracted diagrams. The proof contracts the entire marker
set, finds a short path of the contracted pair through a standard
form, matches all signed lists and restores the incomplete runs. -/
namespace Qwe.Rauzy.Plain

variable {u v w z : Row} {k C : Nat}

/-- Lemma 41 in immutable black labels, **assuming** the
two-representative statement in Appendix B.3. -/
theorem linear_positive (two : TwoRepresentatives C) (h : Basic u v)
    (ns : NoSplit u v) (size : 2 ≤ u.length) (p : Walk k u v w z) :
    Walk ((4*C + 999999999) * u.length) u v w z := by
  obtain ⟨a,b,first,left⟩ := standardize h ns size
  obtain ⟨c,d,last,right⟩ := standardize (p.basic h) (p.ns h ns)
    (by rw [←p.perm.1.length_eq]; exact size)
  have mid := Linear.standard_path two (left.basic h) first last ((left.rev.join p).join right)
  rw [←left.perm.1.length_eq] at mid
  rw [←p.perm.1.length_eq] at right
  exact ((left.join mid).join right.rev).mono (by rw [Nat.add_mul,Nat.add_mul]; omega)

end Qwe.Rauzy.Plain
