import Std

/-!
# Signed ordinary moves and the count of negative wins (§§5.2, 6)

Each row is a permutation of fixed names with a sign for each name. Both
sign functions are retained, so there is no renaming or normalization.
We project away the gap labels in (3), since they do not affect either
the two head names or the signs. In a negative win the moved occurrence
of the loser is barred while the other occurrence is unchanged.

The no-return premise used below concerns the heads at all later moves.
Lemma 21 would imply this premise under its avoidance hypotheses. The
geometric implication in Lemma 21 is not proved in this file.
-/
namespace Qwe.Negative

structure Row where
  names : List Nat
  sign : Nat → Bool

abbrev State := Row × Row

def Valid (s : State) : Prop :=
  s.1.names.Nodup ∧ s.1.names.Perm s.2.names

def Distinct (s : State) : Prop :=
  ∃ x y u v, s.1.names = x :: u ∧ s.2.names = y :: v ∧ x ≠ y

def negative (s : State) (x : Nat) : Bool := s.1.sign x != s.2.sign x

/-- Number of variable names whose two occurrences have opposite signs. -/
def d (s : State) : Nat := s.1.names.countP (negative s)

theorem d_le (s : State) : d s ≤ s.1.names.length := List.countP_le_length

theorem Valid.flip {s : State} (h : Valid s) : Valid s.swap :=
  ⟨h.2.nodup_iff.mp h.1, h.2.symm⟩

theorem d_flip {s : State} (h : Valid s) : d s.swap = d s := by
  unfold d
  rw [h.2.countP_eq (negative s)]
  apply List.countP_congr
  intro x _
  simp only [negative, Prod.fst_swap, Prod.snd_swap]
  cases s.1.sign x <;> cases s.2.sign x <;> decide

structure Event where
  winner : Nat
  loser : Nat
  negWin : Bool
  negLoser : Bool

def Event.isR (a : Event) : Bool := a.negWin && a.negLoser
def Event.isP (a : Event) : Bool := a.negWin && !a.negLoser

/-- The event flags are read from the source rows, never supplied by a hypothesis. -/
def event (s t : Nat → Bool) (x y : Nat) : Event :=
  ⟨x, y, s x != t x, s y != t y⟩

/-- The first row wins and stays fixed. The second row loses its head.
    The two constructors are the two rows of equation (3) with gaps forgotten. -/
inductive Win : Row → Row → Event → Row → Prop where
  | pos {x y : Nat} {w u v : List Nat} {s t : Nat → Bool}
      (diff : x ≠ y) (sign : s x = t x) :
      Win ⟨x :: w, s⟩ ⟨y :: (u ++ x :: v), t⟩ (event s t x y)
        ⟨u ++ y :: x :: v, t⟩
  | neg {x y : Nat} {w u v : List Nat} {s t : Nat → Bool}
      (diff : x ≠ y) (sign : s x ≠ t x) :
      Win ⟨x :: w, s⟩ ⟨y :: (u ++ x :: v), t⟩ (event s t x y)
        ⟨u ++ x :: y :: v, fun i => if i = y then !(t i) else t i⟩

inductive Move : State → Event → State → Prop where
  | top {u v v' : Row} {a : Event} (w : Win u v a v') (ok : Distinct (u,v')) :
      Move (u,v) a (u,v')
  | bottom {v u u' : Row} {a : Event} (w : Win v u a u') (ok : Distinct (u',v)) :
      Move (u,v) a (u',v)

inductive Path : State → List Event → State → Prop where
  | nil (s : State) : Path s [] s
  | cons {s t u : State} {a : Event} {as : List Event} :
      Move s a t → Path t as u → Path s (a :: as) u

theorem Win.perm {u v v' : Row} {a : Event} (w : Win u v a v') :
    v.names.Perm v'.names := by
  cases w with
  | pos => exact List.perm_middle.symm
  | @neg x y w u v s t diff hx =>
    simpa using (List.perm_middle (a := y) (l₁ := u ++ [x]) (l₂ := v)).symm

theorem Move.order {s t : State} {a : Event} (m : Move s a t) :
    s.1.names.Perm t.1.names ∧ s.2.names.Perm t.2.names := by
  cases m with
  | top h _ => exact ⟨.refl _, h.perm⟩
  | bottom h _ => exact ⟨h.perm, .refl _⟩

theorem Move.valid {s t : State} {a : Event} (m : Move s a t) (h : Valid s) :
    Valid t :=
  ⟨m.order.1.nodup_iff.mp h.1, m.order.1.symm.trans (h.2.trans m.order.2)⟩

theorem Move.heads {s t : State} {a : Event} (m : Move s a t) :
    ∃ u v, (s.1.names = a.winner :: u ∧ s.2.names = a.loser :: v) ∨
           (s.1.names = a.loser :: u ∧ s.2.names = a.winner :: v) := by
  cases m with
  | top h _ => cases h <;> exact ⟨_,_,.inl ⟨rfl,rfl⟩⟩
  | bottom h _ => cases h <;> exact ⟨_,_,.inr ⟨rfl,rfl⟩⟩

private def tick (b : Bool) := if b then 1 else 0

/-- Count via the losing row. Its tail is unchanged up to permutation
    and has no further occurrence of the loser. -/
private theorem Win.balance {u v v' : Row} {a : Event} (w : Win u v a v')
    (nd : v.names.Nodup) :
    d (v,u) + tick a.isP = d (v',u) + tick a.isR := by
  have hp := w.perm
  unfold d
  rw [← hp.countP_eq (negative (v',u))]
  cases w with
  | @pos x y w u v s t diff hx =>
    simp [tick, Event.isP, Event.isR, event, hx]
    rfl
  | @neg x y w u v s t diff hx =>
    have hmiss : y ∉ u ++ x :: v := (List.nodup_cons.mp nd).1
    let t' : Nat → Bool := fun i => if i = y then !(t i) else t i
    have ht : (u ++ x :: v).countP (fun i => t i != s i) =
        (u ++ x :: v).countP (fun i => t' i != s i) := by
      apply List.countP_congr
      intro i hi
      have ne : i ≠ y := fun eq => hmiss (eq ▸ hi)
      simp [t', ne]
    change (y :: (u ++ x :: v)).countP (fun i => t i != s i) + _ =
      (y :: (u ++ x :: v)).countP (fun i => t' i != s i) + _
    rw [List.countP_cons, List.countP_cons, ht]
    have hh : (s x != t x) = true := by simp [hx]
    have hy : t' y = !(t y) := by simp [t']
    simp only [event, Event.isP, Event.isR, hh, hy, tick]
    cases s y <;> cases t y <;> simp

theorem Move.balance {s t : State} {a : Event} (m : Move s a t) (h : Valid s) :
    d s + tick a.isP = d t + tick a.isR := by
  have hv := m.valid h
  cases m with
  | top w _ =>
    rw [← d_flip h, ← d_flip hv]
    exact w.balance h.flip.1
  | bottom w _ => exact w.balance h.1

/-- Number of negative winners, counted directly from the recorded heads. -/
def negWins (as : List Event) := as.countP Event.negWin
def rCount (as : List Event) := as.countP Event.isR
def pCount (as : List Event) := as.countP Event.isP

theorem split_wins (as : List Event) : negWins as = pCount as + rCount as := by
  unfold negWins pCount rCount
  induction as with
  | nil => rfl
  | cons a as ih =>
    rw [List.countP_cons, List.countP_cons, List.countP_cons, ih]
    simp only [Event.isP, Event.isR]
    rcases a with ⟨_,_,_ | _,_ | _⟩ <;> simp <;> omega

theorem Path.balance {s t : State} {as : List Event} (p : Path s as t) (h : Valid s) :
    d s + pCount as = d t + rCount as := by
  unfold pCount rCount
  induction p with
  | nil => rfl
  | cons m _ ih =>
    have one := m.balance h
    have tail := ih (m.valid h)
    unfold tick at one
    rw [List.countP_cons, List.countP_cons]
    omega

/-- Equation (4) with d_start moved to the left to avoid truncated subtraction. -/
theorem equation4 {s t : State} {as : List Event} (p : Path s as t) (h : Valid s) :
    pCount as + rCount as + d s = 2 * rCount as + d t := by
  have eq := p.balance h
  omega

theorem negative_win_identity {s t : State} {as : List Event}
    (p : Path s as t) (h : Valid s) :
    negWins as + d s = 2 * rCount as + d t := by
  rw [split_wins, equation4 p h]

theorem Path.names {s t : State} {as : List Event} (p : Path s as t) :
    s.1.names.Perm t.1.names := by
  induction p with
  | nil => exact .refl _
  | cons m _ ih => exact m.order.1.trans ih

theorem negative_win_upper {s t : State} {as : List Event}
    (p : Path s as t) (h : Valid s) :
    negWins as ≤ 2 * rCount as + s.1.names.length := by
  have ht := d_le t
  rw [← p.names.length_eq] at ht
  have eq := negative_win_identity p h
  omega

/-- A loser of type R never appears at either head of a later move.
    The last state need not be tested for the counting argument. -/
def NoReturn : List Event → Prop
  | [] => True
  | a :: as =>
    (a.isR = true → ∀ b ∈ as, a.loser ≠ b.winner ∧ a.loser ≠ b.loser) ∧ NoReturn as

def rLosers (as : List Event) := (as.filter Event.isR).map Event.loser

theorem distinct_losers {as : List Event} (h : NoReturn as) :
    (rLosers as).Nodup := by
  induction as with
  | nil => exact List.nodup_nil
  | cons a as ih =>
    have tail := ih h.2
    by_cases hr : a.isR = true
    · have miss : a.loser ∉ rLosers as := by
        intro hm
        obtain ⟨b, hb, he⟩ := List.mem_map.mp hm
        exact (h.1 hr b (List.mem_filter.mp hb).1).2 he.symm
      simpa [rLosers, hr] using (List.nodup_cons.mpr ⟨miss, tail⟩)
    · simpa [rLosers, hr] using tail

theorem Path.loser_mem {s t : State} {as : List Event} (p : Path s as t) (h : Valid s)
    {a : Event} (ha : a ∈ as) : a.loser ∈ s.1.names := by
  induction p with
  | nil => contradiction
  | cons m _ ih =>
    rcases List.mem_cons.mp ha with rfl | later
    · obtain ⟨u,v,hrows | hrows⟩ := m.heads
      · apply h.2.mem_iff.mpr
        rw [hrows.2]
        exact List.mem_cons_self
      · rw [hrows.1]
        exact List.mem_cons_self
    · exact m.order.1.mem_iff.mpr (ih (m.valid h) later)

theorem rCount_le {s t : State} {as : List Event}
    (p : Path s as t) (h : Valid s) (nr : NoReturn as) :
    rCount as ≤ s.1.names.length := by
  have sub : rLosers as ⊆ s.1.names := by
    intro y hy
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hy
    exact p.loser_mem h (List.mem_filter.mp ha).1
  have bound := (distinct_losers nr).length_le_of_subset sub
  simpa only [rCount, rLosers, List.length_map, List.countP_eq_length_filter] using bound

/-- The bound used for each no-return interval in Section 6.5. -/
theorem noReturn_bound {s t : State} {as : List Event}
    (p : Path s as t) (h : Valid s) (nr : NoReturn as) :
    rCount as ≤ s.1.names.length ∧ negWins as ≤ 3 * s.1.names.length := by
  have r := rCount_le p h nr
  have w := negative_win_upper p h
  omega

/-! ### Condition A and the initial interval (Lemma 18) -/

/-- The value on a barred name is determined by the value on that name. -/
def score (f : Nat → Int) (t : Nat → Bool) (i : Nat) : Int :=
  if t i then -(f i) else f i

def Bounded (f : Nat → Int) := ∀ i, -1 ≤ f i ∧ f i ≤ 1

def values (f : Nat → Int) (r : Row) := r.names.map (score f r.sign)

def SortedOne (v : List Int) :=
  v.head? = some 1 ∧ v.Pairwise (· ≥ ·)

def Witness (f : Nat → Int) (s : State) :=
  SortedOne (values f s.1) ∧ SortedOne (values f s.2)

def ConditionA (s : State) := ∃ f, Bounded f ∧ Witness f s

private def ones (v : List Int) := v.countP (· == 1)
private def pot (f : Nat → Int) (s : State) :=
  ones (values f s.1) + ones (values f s.2)

private theorem SortedOne.restore {a b c : List Int} {y : Int}
    (h : SortedOne (a ++ y :: b)) (eq : c = a ++ b) :
    SortedOne (1 :: c) := by
  have incl : c.Sublist (a ++ y :: b) := by
    rw [eq]
    exact (List.Sublist.cons y (.refl _)).append_left _
  refine ⟨rfl, List.pairwise_cons.mpr ⟨?_, h.2.sublist incl⟩⟩
  intro z hz
  have hm := incl.subset hz
  obtain ⟨l,hl⟩ := List.head?_eq_some_iff.mp h.1
  have hw := h.2
  rw [hl] at hm hw
  rcases List.mem_cons.mp hm with rfl | hm
  · exact Int.le_refl _
  · exact (List.pairwise_cons.mp hw).1 z hm

private theorem score_bounded {f : Nat → Int} (h : Bounded f) (t : Nat → Bool) (i : Nat) :
    -1 ≤ score f t i ∧ score f t i ≤ 1 := by
  have hb := h i
  unfold score
  split <;> omega

private theorem Win.backward {u v v' : Row} {a : Event} (w : Win u v a v')
    {f : Nat → Int} (hf : Bounded f) (nd : v.names.Nodup)
    (hw : SortedOne (values f u)) (ha : SortedOne (values f v')) :
    SortedOne (values f v) ∧
      ones (values f v) = ones (values f v') + tick a.negWin := by
  cases w with
  | @pos x y w u v s t diff hx =>
    have h1 : score f s x = 1 := by simpa [values] using hw.1
    have hx1 : score f t x = 1 := by simpa [score, hx] using h1
    simp only [values, List.map_append, List.map_cons] at ha ⊢
    have h2 := (List.pairwise_cons.mp (List.pairwise_append.mp ha.2).2.1).1
      _ List.mem_cons_self
    have hb := score_bounded hf t y
    have hy : score f t y = 1 := by omega
    constructor
    · rw [hy]
      exact ha.restore rfl
    · simp only [ones, List.countP_cons, List.countP_append, tick, event]
      simp [hx]
      <;> omega
  | @neg x y w u v s t diff hx =>
    let r := fun i => if i = y then !(t i) else t i
    have h1 : score f s x = 1 := by simpa [values] using hw.1
    have hx1 : score f t x = -1 := by
      unfold score at h1 ⊢
      cases hs : s x <;> cases ht : t x <;> simp [hs,ht] at hx h1 ⊢ <;> omega
    have hrx : score f r x = -1 := by simpa [score,r,diff] using hx1
    have hry : score f r y = -score f t y := by
      simp only [score, r]
      cases t y <;> simp
    change SortedOne ((u ++ x :: y :: v).map (score f r)) at ha
    rw [List.map_append, List.map_cons, List.map_cons, hrx, hry] at ha
    have h2 := (List.pairwise_cons.mp (List.pairwise_append.mp ha.2).2.1).1
      _ List.mem_cons_self
    have hb := score_bounded hf t y
    have hy : score f t y = 1 := by omega
    have same : (u ++ x :: v).map (score f r) = (u ++ x :: v).map (score f t) := by
      apply List.map_congr_left
      intro z hz
      have nz : z ≠ y := fun eq => (List.nodup_cons.mp nd).1 (eq ▸ hz)
      simp [score,r,nz]
    rw [List.map_append, List.map_cons, hrx] at same
    change SortedOne (score f t y :: (u ++ x :: v).map (score f t)) ∧
      ones (score f t y :: (u ++ x :: v).map (score f t)) =
        ones ((u ++ x :: y :: v).map (score f r)) + tick (event s t x y).negWin
    rw [hy, ← same]
    constructor
    · have hs : SortedOne ((u.map (score f r) ++ [-1]) ++ (-score f t y) :: v.map (score f r)) := by
        simpa using ha
      exact hs.restore (by simp)
    · rw [List.map_append, List.map_cons, List.map_cons, hrx, hry, hy]
      simp [ones,List.countP_append,tick,event,hx]
      <;> omega

private theorem Move.backward {s t : State} {a : Event} (m : Move s a t)
    {f : Nat → Int} (hf : Bounded f) (hs : Valid s) (h : Witness f t) :
    Witness f s ∧ pot f s = pot f t + tick a.negWin := by
  cases m with
  | top w _ =>
    obtain ⟨old,eq⟩ := w.backward hf hs.flip.1 h.1 h.2
    exact ⟨⟨h.1,old⟩, by simp only [pot, eq, Nat.add_assoc]⟩
  | bottom w _ =>
    obtain ⟨old,eq⟩ := w.backward hf hs.1 h.2 h.1
    exact ⟨⟨old,h.2⟩, by simp only [pot, eq]; omega⟩

private theorem Path.backward {s t : State} {as : List Event} (p : Path s as t)
    {f : Nat → Int} (hf : Bounded f) (hs : Valid s) (h : Witness f t) :
    Witness f s ∧ pot f s = pot f t + negWins as := by
  induction p with
  | nil => exact ⟨h,rfl⟩
  | cons m _ ih =>
    obtain ⟨ht,eq⟩ := ih (m.valid hs) h
    obtain ⟨hw,one⟩ := m.backward hf hs ht
    refine ⟨hw,?_⟩
    simp only [negWins,List.countP_cons] at eq ⊢
    unfold tick at one
    omega

private theorem one_lower {v : List Int} (h : SortedOne v) : 1 ≤ ones v := by
  obtain ⟨u,rfl⟩ := List.head?_eq_some_iff.mp h.1
  simp [ones]

/-- Lemma 18. Condition A propagates to the start of any suffix, and
    the full path contains at most 2n−2 negative wins. -/
theorem initial_bound {s t : State} {as : List Event} (p : Path s as t)
    (hs : Valid s) (h : ConditionA t) :
    ConditionA s ∧ negWins as ≤ 2 * s.1.names.length - 2 := by
  obtain ⟨f,hf,ht⟩ := h
  obtain ⟨hw,eq⟩ := p.backward hf hs ht
  have low : 2 ≤ pot f t := Nat.add_le_add (one_lower ht.1) (one_lower ht.2)
  have up (r : Row) : ones (values f r) ≤ r.names.length := by
    have h : ones (values f r) ≤ (values f r).length := List.countP_le_length
    simpa only [values, List.length_map] using h
  have high : pot f s ≤ s.1.names.length + s.2.names.length := Nat.add_le_add (up _) (up _)
  have len := hs.2.length_eq
  exact ⟨⟨f,hf,hw⟩, by omega⟩

theorem Path.valid {s t : State} {as : List Event} (p : Path s as t) (h : Valid s) :
    Valid t := by
  induction p with
  | nil => exact h
  | cons m _ ih => exact ih (m.valid h)

/-- Every intermediate state admits the same witness as the final state. -/
theorem initial_intermediate {s u t : State} {as bs : List Event}
    (p : Path s as u) (q : Path u bs t) (hs : Valid s)
    {f : Nat → Int} (hf : Bounded f) (ht : Witness f t) : Witness f u :=
  (q.backward hf (p.valid hs) ht).1

end Qwe.Negative
