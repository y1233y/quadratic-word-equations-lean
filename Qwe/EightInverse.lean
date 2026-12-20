import Qwe.EightNumber

/-! Inverse to contraction on a fourteen-point cycle. The old points keep
their numbers, and 14 and 15 are the two inserted endpoints. The new
numbering starts at 0 and records where these endpoints occur. -/
namespace Qwe.Rauzy.EightPairs

def insertPair (M : Nat → Nat) (u i : Nat) :=
  if i = 14 then u else if i = 15 then M u else
    if i = u then 14 else if i = M u then 15 else M i

private def tour (t b : Nat → Nat) : Nat → Nat → List Nat
  | 0, _ => []
  | m+1, i => i :: t i :: (if b (t i) = 0 then [] else tour t b m (b (t i)))

private def inserted (strict : Bool) (t b : Nat → Nat) (k : Nat) (p : Nat → Nat) (e : Pair) :=
  decide (2 ≤ k ∧ k ≤ 8 ∧ (if strict then Candidate k e else Admissible k e) ∧
    ((p e.1 = 14 ∧ p e.2 = 15) ∨ (p e.1 = 15 ∧ p e.2 = 14))) &&
  decide (((List.range 16).map p).Perm (List.range 16)) && decide (p 0 = 0) &&
  (List.range 16).all fun i => decide (t (p i) = p (T i) ∧ b (p i) = p (B k i))

private def testInsertion (strict : Bool) (u v : Nat) :=
  let t := insertPair T u
  let b := insertPair (lower 7 7) v
  let first := tour t b 8 0
  let k := first.length / 2
  let start := ((List.range 16).find? fun i => !first.contains i).getD 0
  let xs := first ++ tour t b (8-k) start
  let i := xs.idxOf 14
  let j := xs.idxOf 15
  inserted strict t b k (fun z => xs[z]?.getD 0) (min i j,max i j)

private def testAll :=
  ((List.range 14).filter fun u => decide (u ≠ 0 ∧ T u ≠ 0)).all fun u =>
    ((List.range 14).filter fun v => decide (v ≠ 0 ∧ lower 7 7 v ≠ 0)).all (testInsertion true u)

/-- When one of the two root edges survives, the other may be
subdivided. This still gives a root cycle of half-length at least two
and an admissible pair. -/
private def testArms :=
  (List.range 14).all fun u =>
    ((List.range 14).filter fun v =>
      decide ((u ≠ 0 ∧ T u ≠ 0) ∨ (v ≠ 0 ∧ lower 7 7 v ≠ 0))).all
        (testInsertion false u)

private theorem arms : testArms = true := by decide +kernel

private theorem verified : testAll = true := by decide +kernel

variable {u v : Nat}

theorem number_eight_candidate (hu : u < 14) (hv : v < 14)
    (hu0 : u ≠ 0) (htu : T u ≠ 0) (hv0 : v ≠ 0) (hbv : lower 7 7 v ≠ 0) :
    ∃ k p, 2 ≤ k ∧ k ≤ 8 ∧
      Numbered 8 k (insertPair T u) (insertPair (lower 7 7) v) (List.range 16) p ∧
      ∃ e, Candidate k e ∧ ((p e.1 = 14 ∧ p e.2 = 15) ∨ (p e.1 = 15 ∧ p e.2 = 14)) := by
  have ok := verified
  unfold testAll at ok
  have row := List.all_eq_true.mp ok u (List.mem_filter.mpr
    ⟨List.mem_range.mpr hu,decide_eq_true ⟨hu0,htu⟩⟩)
  have cell := List.all_eq_true.mp row v (List.mem_filter.mpr
    ⟨List.mem_range.mpr hv,decide_eq_true ⟨hv0,hbv⟩⟩)
  simp only [testInsertion,inserted,Bool.and_eq_true,decide_eq_true_eq,
    List.all_eq_true,List.mem_range] at cell
  obtain ⟨⟨⟨⟨lo,hi,cand,ends⟩,points⟩,root⟩,matchings⟩ := cell
  exact ⟨_,_,lo,hi,⟨points,root,fun i h => (matchings i h).1,
    fun i h => (matchings i h).2⟩,_,cand,ends⟩

theorem number_eight_arm (hu : u < 14) (hv : v < 14)
    (safe : (u ≠ 0 ∧ T u ≠ 0) ∨ (v ≠ 0 ∧ lower 7 7 v ≠ 0)) :
    ∃ k p, 2 ≤ k ∧ k ≤ 8 ∧
      Numbered 8 k (insertPair T u) (insertPair (lower 7 7) v) (List.range 16) p ∧
      ∃ e, Admissible k e ∧ ((p e.1 = 14 ∧ p e.2 = 15) ∨ (p e.1 = 15 ∧ p e.2 = 14)) := by
  have ok := arms
  unfold testArms at ok
  have row := List.all_eq_true.mp ok u (List.mem_range.mpr hu)
  have cell := List.all_eq_true.mp row v (List.mem_filter.mpr
    ⟨List.mem_range.mpr hv,decide_eq_true safe⟩)
  simp only [testInsertion,inserted,Bool.and_eq_true,decide_eq_true_eq,
    List.all_eq_true,List.mem_range] at cell
  obtain ⟨⟨⟨⟨lo,hi,adm,ends⟩,points⟩,root⟩,matchings⟩ := cell
  exact ⟨_,_,lo,hi,⟨points,root,fun i h => (matchings i h).1,
    fun i h => (matchings i h).2⟩,_,adm,ends⟩

theorem number_eight (hu : u < 14) (hv : v < 14)
    (hu0 : u ≠ 0) (htu : T u ≠ 0) (hv0 : v ≠ 0) (hbv : lower 7 7 v ≠ 0) :
    ∃ k p, 2 ≤ k ∧ k ≤ 8 ∧
      Numbered 8 k (insertPair T u) (insertPair (lower 7 7) v) (List.range 16) p := by
  obtain ⟨k,p,lo,hi,h,_⟩ := number_eight_candidate hu hv hu0 htu hv0 hbv
  exact ⟨k,p,lo,hi,h⟩

end Qwe.Rauzy.EightPairs
