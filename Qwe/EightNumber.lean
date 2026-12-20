import Qwe.EightPairs

/-! Canonical numbering after deletion. The first check uses only pairs in
the eight-name diagram. The second check is independent of the first, on
a single numbered fourteen-point cycle. The two certificates compose by
transport along the first numbering. -/

namespace Qwe.Rauzy.EightPairs

/-- Bottom partner on cycles of half-lengths k and n-k. -/
def lower (n k i : Nat) :=
  if i % 2 = 0 then
    if i = 0 then 2*k-1 else if i = 2*k then 2*n-1 else i-1
  else
    if i+1 = 2*k then 0 else if i = 2*n-1 then 2*k else i+1

theorem lower_eight (k : Nat) : lower 8 k = B k := rfl

def remaining (n : Nat) (e : Pair) :=
  (List.range (2*n)).filter fun i => decide (Avoid e i)

/-- The numbering maps canonical indices to points of the surviving diagram. -/
structure Numbered (n k : Nat) (t b : Nat → Nat) (support : List Nat)
    (p : Nat → Nat) : Prop where
  points : ((List.range (2*n)).map p).Perm support
  root : p 0 = 0
  top : ∀ i, i < 2*n → t (p i) = p (T i)
  bottom : ∀ i, i < 2*n → b (p i) = p (lower n k i)

variable {k n : Nat} {e f : Pair} {t b p : Nat → Nat} {support : List Nat}

private def walk (t b : Nat → Nat) : Nat → Nat → List Nat
  | 0, _ => []
  | m+1, i => i :: t i :: (if b (t i) = 0 then [] else walk t b m (b (t i)))

private def number (xs : List Nat) (i : Nat) : Nat := xs[i]?.getD 0

private def verify (n k : Nat) (t b : Nat → Nat) (support : List Nat)
    (p : Nat → Nat) : Bool :=
  decide (((List.range (2*n)).map p).Perm support) && decide (p 0 = 0) &&
  (List.range (2*n)).all fun i => decide (t (p i) = p (T i) ∧ b (p i) = p (lower n k i))

private theorem sound (h : verify n k t b support p = true) : Numbered n k t b support p := by
  simp only [verify, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_range] at h
  exact ⟨h.1.1, h.1.2, fun i lt => (h.2 i lt).1, fun i lt => (h.2 i lt).2⟩

private def filterPairs (n : Nat) (accept : Pair → Bool) :=
  ((List.range (2*n)).flatMap fun x =>
    (List.range (2*n)).map (fun y => (x,y))).filter accept

private theorem covered {accept : Pair → Bool} (x : e.1 < 2*n) (y : e.2 < 2*n)
    (a : accept e = true) : e ∈ filterPairs n accept := by
  exact List.mem_filter.mpr ⟨List.mem_flatMap.mpr ⟨e.1,List.mem_range.mpr x,
    List.mem_map.mpr ⟨e.2,List.mem_range.mpr y,rfl⟩⟩,a⟩

private def checkSeven (k : Nat) :=
  (filterPairs 8 (fun e => decide (Admissible k e))).all fun e =>
    let t := bypass T e
    let b := bypass (B k) e
    verify 7 7 t b (remaining 8 e) (number (walk t b 7 0))

private theorem seven2 : checkSeven 2 = true := by decide +kernel

private theorem seven3 : checkSeven 3 = true := by decide +kernel
private theorem seven4 : checkSeven 4 = true := by decide +kernel
private theorem seven5 : checkSeven 5 = true := by decide +kernel
private theorem seven6 : checkSeven 6 = true := by decide +kernel
private theorem seven7 : checkSeven 7 = true := by decide +kernel
private theorem seven8 : checkSeven 8 = true := by decide +kernel

private theorem checkedSeven (lo : 2 ≤ k) (hi : k ≤ 8) : checkSeven k = true := by
  have cases : k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 := by omega
  rcases cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact seven2
  · exact seven3
  · exact seven4
  · exact seven5
  · exact seven6
  · exact seven7
  · exact seven8

/-- Deleting one admissible pair always leaves a single cycle. -/
theorem number_seven (lo : 2 ≤ k) (hi : k ≤ 8) (a : Admissible k e) :
    ∃ p, Numbered 7 7 (bypass T e) (bypass (B k) e) (remaining 8 e) p := by
  have h := checkedSeven lo hi
  unfold checkSeven at h
  exact ⟨_, sound (List.all_eq_true.mp h e
    (covered (Nat.lt_trans a.2.1 a.2.2.1) a.2.2.1 (decide_eq_true a)))⟩

/-- Conditions for the second deletion, in the coordinates of a
single fourteen-point cycle. Both endpoint orders are allowed. -/
def Removable (e : Pair) : Prop :=
  0 < e.1 ∧ e.1 < 14 ∧ 0 < e.2 ∧ e.2 < 14 ∧ e.1 ≠ e.2 ∧
  T e.1 ≠ e.2 ∧ lower 7 7 e.1 ≠ e.2 ∧ bypass T e 0 ≠ bypass (lower 7 7) e 0

instance (e : Pair) : Decidable (Removable e) := by unfold Removable; infer_instance

private def checkSix :=
  (filterPairs 7 (fun e => decide (Removable e))).all fun e =>
    let t := bypass T e
    let b := bypass (lower 7 7) e
    let sup := remaining 7 e
    let first := walk t b 6 0
    let k := first.length / 2
    let start := (sup.find? fun i => !first.contains i).getD 0
    let rest := walk t b (6-k) start
    decide (2 ≤ k ∧ k ≤ 6) && verify 6 k t b sup (number (first ++ rest))

private theorem checkedSix : checkSix = true := by decide +kernel

theorem number_six_of_seven (a : Removable e) :
    ∃ j p, 2 ≤ j ∧ j ≤ 6 ∧
      Numbered 6 j (bypass T e) (bypass (lower 7 7) e) (remaining 7 e) p := by
  have h := checkedSix
  unfold checkSix at h
  have pass := List.all_eq_true.mp h e (covered a.2.1 a.2.2.2.1 (decide_eq_true a))
  obtain ⟨l,r⟩ := Bool.and_eq_true_iff.mp pass
  obtain ⟨lo,hi⟩ := of_decide_eq_true l
  exact ⟨_,_,lo,hi,sound r⟩


theorem remaining_nodup (n : Nat) (e : Pair) : (remaining n e).Nodup :=
  List.filter_sublist.nodup List.nodup_range

theorem mem_remaining {i : Nat} : i ∈ remaining n e ↔ i < 2*n ∧ Avoid e i := by
  simp only [remaining, List.mem_filter, List.mem_range, decide_eq_true_eq]

theorem Numbered.mem (h : Numbered n k t b support p) {i : Nat} (hi : i < 2*n) :
    p i ∈ support :=
  h.points.mem_iff.mp (List.mem_map.mpr ⟨i,List.mem_range.mpr hi,rfl⟩)

theorem Numbered.preimage (h : Numbered n k t b support p) {i : Nat} (hi : i ∈ support) :
    ∃ j, j < 2*n ∧ p j = i := by
  obtain ⟨j,hj,q⟩ := List.mem_map.mp (h.points.mem_iff.mpr hi)
  exact ⟨j,List.mem_range.mp hj,q⟩

private theorem nodup_inj {l : List Nat} (h : (l.map p).Nodup) {x y : Nat}
    (hx : x ∈ l) (hy : y ∈ l) (eq : p x = p y) : x = y := by
  induction l with
  | nil => contradiction
  | cons z l ih =>
    obtain ⟨hu,ht⟩ := List.nodup_cons.mp h
    rcases List.mem_cons.mp hx with rfl|a <;> rcases List.mem_cons.mp hy with rfl|b
    · rfl
    · exact False.elim (hu (List.mem_map.mpr ⟨_,b,eq.symm⟩))
    · exact False.elim (hu (List.mem_map.mpr ⟨_,a,eq⟩))
    · exact ih ht a b

theorem Numbered.inj (h : Numbered n k t b support p) (d : support.Nodup)
    {x y : Nat} (hx : x < 2*n) (hy : y < 2*n) : p x = p y ↔ x = y :=
  ⟨nodup_inj (h.points.symm.nodup d) (List.mem_range.mpr hx) (List.mem_range.mpr hy),
    congrArg p⟩

private theorem bypass_map {M N : Nat → Nat} {x y i : Nat}
    (h : Numbered 7 7 t b support p) (d : support.Nodup)
    (rel : ∀ i, i < 14 → M (p i) = p (N i))
    (hx : x < 14) (hy : y < 14) (hi : i < 14) (bound : N i < 14) :
    bypass M (p x,p y) (p i) = p (bypass N (x,y) i) := by
  simp only [bypass,rel x hx,rel y hy,rel i hi,h.inj d bound hx,h.inj d bound hy,
    apply_ite p]

private theorem top_bound {i : Nat} (hi : i < 14) : T i < 14 := by
  unfold T; split <;> omega

private theorem bottom_bound {i : Nat} (hi : i < 14) : lower 7 7 i < 14 := by
  unfold lower; split <;> split <;> first | omega | split <;> omega

private theorem numbered_composite {x y j : Nat} {u : Nat → Nat}
    (h : Numbered 7 7 t b support p) (d : support.Nodup)
    (hx : x < 14) (hy : y < 14)
    (v : Numbered 6 j (bypass T (x,y)) (bypass (lower 7 7) (x,y)) (remaining 7 (x,y)) u) :
    Numbered 6 j (bypass t (p x,p y)) (bypass b (p x,p y))
      (support.filter fun i => decide (Avoid (p x,p y) i)) (p ∘ u) := by
  constructor
  · have points := h.points.filter (fun i => decide (Avoid (p x,p y) i))
    rw [List.filter_map] at points
    have eq : List.filter ((fun i => decide (Avoid (p x,p y) i)) ∘ p) (List.range 14) =
        remaining 7 (x,y) := by
      apply List.filter_congr
      intro z hz
      have lz := List.mem_range.mp hz
      simp only [Function.comp_apply,Avoid,Ne,h.inj d hx lz,h.inj d hy lz]
    rw [show 2*7 = 14 from rfl,eq] at points
    rw [← List.map_map]
    exact (v.points.map p).trans points
  · exact (congrArg p v.root).trans h.root
  · intro i hi
    have l := (mem_remaining.mp (v.mem hi)).1
    exact (bypass_map h d h.top hx hy l (top_bound l)).trans (congrArg p (v.top i hi))
  · intro i hi
    have l := (mem_remaining.mp (v.mem hi)).1
    exact (bypass_map h d h.bottom hx hy l (bottom_bound l)).trans
      (congrArg p (v.bottom i hi))


/-- Perform the second deletion in any numbering of the seven-name
diagram. The compatibility conditions refer only to the original points. -/
theorem Numbered.remove (h : Numbered 7 7 t b support p) (d : support.Nodup)
    (mx : f.1 ∈ support) (my : f.2 ∈ support)
    (nx : 0 < f.1) (xy : f.1 < f.2)
    (nt : t f.1 ≠ f.2) (nb : b f.1 ≠ f.2)
    (root : bypass t f 0 ≠ bypass b f 0) :
    ∃ j u, 2 ≤ j ∧ j ≤ 6 ∧ Numbered 6 j (bypass t f) (bypass b f)
      (support.filter fun i => decide (Avoid f i)) u := by
  rcases f with ⟨a,b'⟩
  obtain ⟨x,hx,rfl⟩ := h.preimage mx
  obtain ⟨y,hy,rfl⟩ := h.preimage my
  have good : Removable (x,y) := by
    change 0 < p x at nx
    change p x < p y at xy
    refine ⟨?_,hx,?_,hy,?_,?_,?_,?_⟩
    · change 0 < x
      by_cases hz : x = 0
      · rw [hz,h.root] at nx
        contradiction
      omega
    · change 0 < y
      by_cases hz : y = 0
      · rw [hz,h.root] at xy
        contradiction
      omega
    · exact fun eq => (Nat.ne_of_lt xy) (congrArg p eq)
    · exact fun eq => nt ((h.top x hx).trans (congrArg p eq))
    · exact fun eq => nb ((h.bottom x hx).trans (congrArg p eq))
    · intro eq
      apply root
      rw [← h.root,bypass_map h d h.top hx hy (by decide : 0 < 14) (by decide),
        bypass_map h d h.bottom hx hy (by decide : 0 < 14) (by decide),eq]
  obtain ⟨j,u,lo,hi,v⟩ := number_six_of_seven good
  exact ⟨_,_,lo,hi,numbered_composite h d hx hy v⟩

/-- A compatible exchange has a six-name intermediate of one of the
five canonical types. No restriction to a selected exchange route is needed. -/
theorem number_six (lo : 2 ≤ k) (hi : k ≤ 8) (a : Admissible k e)
    (b : Admissible k f) (s : Step k e f) :
    ∃ j p, 2 ≤ j ∧ j ≤ 6 ∧
      Numbered 6 j (bypass (bypass T e) f) (bypass (bypass (B k) e) f)
        ((remaining 8 e).filter fun i => decide (Avoid f i)) p := by
  obtain ⟨_,h⟩ := number_seven lo hi a
  obtain ⟨x,y,nt,nb,_,root⟩ := s.1
  exact h.remove (remaining_nodup _ _)
    (mem_remaining.mpr ⟨Nat.lt_trans b.2.1 b.2.2.1,x⟩)
    (mem_remaining.mpr ⟨b.2.2.1,y⟩) b.1 b.2.1 nt nb root

end Qwe.Rauzy.EightPairs
