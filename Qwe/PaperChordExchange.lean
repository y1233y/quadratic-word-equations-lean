import Qwe.PaperNoParallel

/-! §14.2. The two orders in the outer paths of the two sides.
An inversion gives alternating visits in the original chord diagram.
Apply the principal-matrix argument of §8.4 to these very chords. -/
namespace Qwe.Rauzy.PaperChord
open Select Promote Near Marked Innermost

/-- On paths 7 and 5 the upper row is read backwards. -/
private theorem upper_order {r v t w s u i j x y a b : Nat}
    (p : Upper r v t w s u i j x a) (q : Upper r v t w s u i j y b)
    (px : x < i ∨ j < x) (py : y < i ∨ j < y) (ij : i < j) (xy : x < y) :
    r + v + t ≤ b ∧ b < a := by
  unfold Upper at p q
  omega

/-- On paths 2 and 4 the lower row is read forwards. -/
private theorem lower_order {r v t w s i j x y a b : Nat}
    (p : Lower r v t w s i j x a) (q : Lower r v t w s i j y b)
    (px : x < i ∨ j < x) (py : y < i ∨ j < y) (ij : i < j) (yx : y < x) :
    b < a ∧ a < r + v + t := by
  unfold Lower at p q
  omega

/-- These chords use paths 2 or 4 on one side and 7 or 5 on the other. -/
def OuterPaths (s : State) (i j x : Nat) :=
  (U s x < U s i ∨ U s j < U s x) ∧ (V s x < V s i ∨ V s j < V s x)

/-- If x is before y above and y is before x below, the traversal
visits y,x,y,x. Exactly one visit to y is between the visits to x. -/
theorem crossing_info (P : Board) (v : Proper P.state)
    (p : Shape P.state P.B.name P.C.name)
    {D : Chords.Diagram P.extra.length} (chart : Chart D P.extra.get P.word)
    (u w : Fin P.extra.length)
    (x : OuterPaths P.state P.B.name P.C.name (P.extra.get u))
    (y : OuterPaths P.state P.B.name P.C.name (P.extra.get w))
    (xy : U P.state (P.extra.get u) < U P.state (P.extra.get w))
    (yx : V P.state (P.extra.get w) < V P.state (P.extra.get u)) :
    D.H u w = true := by
  obtain ⟨a,au,pa⟩ := upper_position P v.1 chart u
  obtain ⟨b,bw,pb⟩ := upper_position P v.1 chart w
  obtain ⟨c,cu,pc⟩ := lower_position P v.1 chart u
  obtain ⟨d,dw,pd⟩ := lower_position P v.1 chart w
  have ⟨cut,ba⟩ := upper_order pa pb x.1 y.1 p.up xy
  have ⟨dc,mid⟩ := lower_order pc pd x.2 y.2 p.down yx
  have cb := Nat.lt_of_lt_of_le mid cut
  have ne : u ≠ w := by rintro rfl; exact Nat.lt_irrefl _ xy
  apply Classical.byContradiction
  intro no
  have inside := (both_visits ne no cu au (Nat.ne_of_lt (Nat.lt_trans cb ba)) bw dw).mp
    (.inl ⟨cb,ba⟩)
  unfold insideArc at inside
  omega

variable {s : State} {i j x y : Nat}

/-- A chord whose path numbers do not differ by three cannot be in
such an inversion. The off-diagonal entry is one by the alternating
visits above. The two diagonal entries vanish by the twist lemma.
Thus §8.4 restores a regular two-by-two principal matrix and applies
the conditional exchange on the resulting single cycle. -/
theorem forbidden (c : Near.Context s i j) (mx : Other s x) (my : Other s y)
    (ox : OuterPaths s i j x) (oy : OuterPaths s i j y)
    (xy : U s x < U s y) (bad : ¬ (Three s i j x ∧ Three s i j y)) :
    ¬ V s y < V s x := by
  intro yx
  obtain ⟨P,rfl,rfl,rfl⟩ := decompose c.ok c.cl c.sh
  have extra {z} (mz : Other P.state z) (oz : OuterPaths P.state P.B.name P.C.name z) :
      z ∈ P.extra := by
    have a : z ≠ P.A.name := mz.2.1
    have b : z ≠ P.D.name := mz.2.2
    have up := c.sh.up
    have out := oz.1
    have i : z ≠ P.B.name := by rintro rfl; omega
    have j : z ≠ P.C.name := by rintro rfl; omega
    exact (List.mem_append.mp (P.top_perm.mem_iff.mp mz.1)).resolve_left
      (by simp [Board.base,a,b,i,j])
  obtain ⟨u,rfl⟩ := List.mem_iff_get.mp (extra mx ox)
  obtain ⟨w,rfl⟩ := List.mem_iff_get.mp (extra my oy)
  have ne : u ≠ w := by rintro rfl; exact Nat.lt_irrefl _ xy
  obtain ⟨D,chart⟩ := P.index c.ok.1
  have cross := crossing_info P c.ok c.sh chart u w ox oy xy yx
  have zero (z : Fin P.extra.length) : D.same z = false := by
    apply Bool.eq_false_iff.mpr
    intro same
    exact c.far ⟨_,c.ok,P.seven c.ok c.hi c.cl c.sh chart z same,
      (Equivalent.refl _).cost.mono (Nat.zero_le _)⟩
  exact bad ((Innermost.crossing P c.ok c.hi c.cl c.sh chart u w ne zero cross).resolve_right
    (no_trip c.ok c.far))

end Qwe.Rauzy.PaperChord
