import Qwe.ReturnStep

/-! The last R move whose loser lies in a fixed solid set K.
Track its winner in the winning row and relative to the recorded loser
in both rows. A change to positive makes the winner itself recorded
and outside K. The latter alternative is impossible for the first
positive component since it is an initial segment of both orders. -/
namespace Qwe.Rauzy.Return
open Select

variable {s t : State} {a : Act} {d b : Bool} {x i j : Nat}
  {K P' : Nat → Prop} {P : State → Prop} {L : List Nat}

theorem Solid.back (solid : Solid t K) (m : Move s a t) (v : Valid s)
    (l : Layout s a.2 t d) (outside : ¬K a.2.loser) : Solid s K := by
  have ne (i : Nat) (hi : K i) : i ≠ a.2.loser := fun e => outside (e ▸ hi)
  refine ⟨fun i hi => (mem_step m).mpr (solid.mem i hi),?_,?_⟩
  · intro i hi
    exact ((m.forget v).untouched (ne i hi)).symm.trans (solid.positive i hi)
  · intro A hit down
    exact solid.whole A hit fun b i j h k a lt =>
      down b i j h k a ((l.order b (ne i h) (ne j k)).mpr lt)

theorem Layout.winner_first (_l : Layout s a.2 t d) (m : Move s a t) (v : Valid s)
    (z : a.2.negWin = false) (solid : Solid t K)
    (miss : ∃ i, K i ∧ ¬ Active t i) (b : Bool) : First t K b a.2.winner := by
  have win := m.active_head v (i := a.2.winner) (.inl rfl) ((flags m v).1.trans z)
  exact solid.before (m.valid v) ((m.active v z _).mpr win) miss b

theorem Layout.loser_first (l : Layout s a.2 t d) (m : Move s a t) (v : Valid s)
    (z : a.2.negWin = false) (solid : Solid t K)
    (miss : ∃ i, K i ∧ ¬ Active t i) : First t K (!d) a.2.loser := by
  intro i hi
  have near := l.follow (m.valid v) z
  have ahead := l.winner_first m v z solid miss (!d) i hi
  omega

theorem Layout.outside (l : Layout s a.2 t d) (m : Move s a t) (v : Valid s)
    (solid : Solid t K) (miss : a.2.negWin = false → ∃ i, K i ∧ ¬ Active t i)
    (no : a.2.isR = true → ¬ K a.2.loser) : ¬ K a.2.loser := by
  intro k
  cases z : a.2.negWin with
  | false => exact Nat.lt_irrefl _ (l.loser_first m v z solid (miss z) _ k)
  | true =>
    have pos := solid.positive _ k
    rw [Positive,(flags m v).2.2.2,z] at pos
    exact no (by simpa [Negative.Event.isR,z] using pos) k

/-- Information about the most recent R winner. The second branch
remembers that the winner later lost an R move outside K. -/
def Support (s : State) (K : Nat → Prop) (L : List Nat) :=
  ∃ b ∈ L, K b ∧ ∃ w, Mem s w ∧
    ((Neg s w ∧ (∃ d, First s K d w) ∧ ∀ d, pos s d w < pos s d b) ∨
     (w ∈ L ∧ ¬ K w ∧ ∃ d, pos s d w < pos s d b))

theorem recorded_ne (m : Move s a t) (v : Valid s) (away : Away s L)
    (p : AllPositive s L) (hi : i ∈ L) : i ≠ a.2.loser :=
  fun e => away i hi (m.active_head v (.inr e) (p i hi))

theorem fresh (m : Move s a t) (v : Valid s) (l : Layout s a.2 t d)
    (z : a.2.isR = true) (k : K a.2.loser) (solid : Solid t K) :
    Support t K (record L a) := by
  have win := (Bool.and_eq_true _ _ |>.mp z).1
  have h : Neg t a.2.winner := (flags m v).2.1.trans win
  have mw := (mem_step m).mp (l.winner v)
  have first : First t K d a.2.winner := by
    intro i hi
    have diff : a.2.winner ≠ i := fun e => by
      subst i; have x := solid.positive _ hi
      unfold Positive at x; unfold Select.Neg at h; simp [x] at h
    have ne := different (m.valid v) d mw (solid.mem i hi) diff
    have head := l.win_head
    omega
  refine ⟨_,record_fresh z,k,_,mw,.inl ⟨h,⟨d,first⟩,?_⟩⟩
  intro b
  rcases nondist d b with rfl|rfl
  · exact first _ k
  · have near := l.precede (m.valid v) win
    omega

private theorem preserve (m : Move s a t) (v : Valid s) (l : Layout s a.2 t d)
    (away : Away s L) (p : AllPositive s L)
    (miss : a.2.negWin = false → ∃ i, K i ∧ ¬ Active t i)
    (solid : Solid t K) (outside : ¬K a.2.loser) (h : Support s K L) :
    Support t K (record L a) := by
  obtain ⟨b,hb,kb,w,mw,u⟩ := h
  have nb := recorded_ne m v away p hb
  refine ⟨b,record_old hb _,kb,w,(mem_step m).mp mw,?_⟩
  rcases u with ⟨neg,⟨c,first⟩,less⟩|⟨r,no,side,lt⟩
  · by_cases hit : w = a.2.loser
    · subst w
      cases z : a.2.negWin with
      | true =>
        have r : a.2.isR = true :=
          Bool.and_eq_true _ _ |>.mpr ⟨z,(flags m v).2.2.1.symm.trans neg⟩
        exact .inr ⟨record_fresh r,outside,d,by rw [← l.wins,← l.wins]; exact less d⟩
      | false =>
        have neg' : Neg t a.2.loser := by
          rw [Select.Neg,(flags m v).2.2.2,z]
          simpa using (flags m v).2.2.1.symm.trans neg
        have prev := l.loser_first m v z solid (miss z)
        -- Preserve the row which won at the last R move in K, even
        -- when w itself is moved by a positive winner in the other row.
        have original : First t K c a.2.loser := by
          rcases nondist d c with rfl|rfl
          · intro i hi
            rw [←l.wins,←l.wins]
            exact first i hi
          · exact prev
        refine .inl ⟨neg',⟨c,original⟩,fun side => ?_⟩
        rcases nondist d side with rfl|rfl
        · rw [←l.wins,←l.wins]
          exact less _
        · exact prev b kb
    · have neg' : Neg t w := ((m.forget v).untouched hit).trans neg
      refine .inl ⟨neg',⟨c,?_⟩,fun side => (l.order side hit nb).mp (less side)⟩
      exact fun i hi => (l.order c hit (fun e => outside (e ▸ hi))).mp (first i hi)
  · exact .inr ⟨record_old r _,no,side,(l.order side (recorded_ne m v away p r) nb).mp lt⟩

theorem support_step (m : Move s a t) (v : Valid s)
    (away : Away s L) (p : AllPositive s L)
    (miss : a.2.negWin = false → ∃ i, K i ∧ ¬ Active t i)
    (solid : Solid t K) (hit : ∃ i ∈ record L a, K i)
    (ih : Solid s K → (∃ i ∈ L, K i) → Support s K L) :
    Support t K (record L a) := by
  obtain ⟨d,l⟩ := layout m v
  by_cases last : a.2.isR = true ∧ K a.2.loser
  · exact fresh m v l last.1 last.2 solid
  have outside := l.outside m v solid miss (fun r k => last ⟨r,k⟩)
  obtain ⟨i,hi,ki⟩ := hit
  have old : i ∈ L := by
    unfold record at hi
    split at hi
    · exact (List.mem_cons.mp hi).resolve_left (fun eq => outside (eq ▸ ki))
    · exact hi
  exact preserve m v l away p miss solid outside (ih (solid.back m v l outside) ⟨_,old,ki⟩)

theorem history_support (v : ∀ s, P s → Valid s) (hist : History P s L)
    (away : Away s L) (solid : Solid s K) (hit : ∃ i ∈ L, K i) :
    Support s K L := by
  induction hist with
  | nil =>
    obtain ⟨_,h,_⟩ := hit
    contradiction
  | @snoc s t L a old pre m _ ih =>
    refine support_step m (v _ old.last) pre (old.positive v) ?_ solid hit (ih pre)
    obtain ⟨i,hi,ki⟩ := hit
    exact fun _ => ⟨i,ki,away i hi⟩

/-- The initial negative string of some row contains a negative
variable which is before a member of the active set in the other row. -/
def Shadow (s : State) :=
  ∃ b, Active s b ∧ ∃ w, Mem s w ∧ Neg s w ∧
    (∃ d, First s (Active s) d w) ∧ ∀ d, pos s d w < pos s d b

theorem shadow (v : ∀ s, P s → Valid s) (hist : History P s L)
    (away : Away s L) (m : Move s a t) (pt : P t)
    (neg : a.2.negWin = true) (hit : ∃ i ∈ record L a, Active t i) :
    Shadow t := by
  have wt := v _ pt
  have pos := hist.positive v
  have last := History.snoc hist away m pt
  obtain ⟨b,_,active,w,mw,good⟩ := support_step m (v _ hist.last) away pos
    (fun eq => by rw [eq] at neg; contradiction) (active_solid wt) hit
    (fun solid hit => history_support v hist away solid hit)
  rcases good with main|⟨r,no,side,lt⟩
  · exact ⟨b,active,w,mw,main⟩
  · exact False.elim (no (before_active wt mw (last.positive v w r) active lt))

end Qwe.Rauzy.Return
