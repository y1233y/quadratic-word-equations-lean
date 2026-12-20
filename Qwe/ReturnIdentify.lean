import Qwe.ReturnHistory

/-! Identification of the entry move. The argument handles both
directions without changing the names. A violation of the local
ordering rule for the initial negative string is the only alternative
to an R step whose loser is already active immediately afterwards. -/
namespace Qwe.Rauzy.Return
open Select
variable {s t : State} {a : Act} {d b : Bool} {x i j : Nat}
  {P : State → Prop} {L : List Nat}

/-- An occurrence strictly precedes some member of the positive component. -/
def Inner (s : State) (d : Bool) (i : Nat) :=
  ∃ j, Active s j ∧ pos s d i < pos s d j

/-- The initial string violates the reverse order or the requirement
that the variables inside in both rows come first. -/
def BadOrder (s : State) (d : Bool) :=
  ∃ i j, Mem s i ∧ Mem s j ∧ Neg s i ∧ Neg s j ∧
    First s (Active s) d j ∧ pos s d i < pos s d j ∧ Inner s (!d) j ∧
    (¬Inner s (!d) i ∨ pos s (!d) j = pos s (!d) i + 1)

theorem opp_head (l : Layout s a.2 t d) (m : Move s a t) (v : Valid s)
    (neg : a.2.negWin = true) (hit : HasPositiveHead t) :
    ∃ z, Active t z ∧ pos t (!d) z = 0 := by
  obtain ⟨z,atHead,pz⟩ := hit
  have vz := m.valid v
  have posz := pos_bool.mp pz
  obtain ⟨b,h⟩ : ∃ b, (row t b).head? = some z := by
    rcases atHead with h|h
    · exact ⟨false,h⟩
    · exact ⟨true,h⟩
  obtain ⟨u,hu⟩ := List.head?_eq_some_iff.mp h
  have mz := (member vz b).mp (show z ∈ row t b by rw [hu]; simp)
  have zero : pos t b z = 0 := by simp [pos,hu]
  rcases nondist d b with rfl|rfl
  · have diff : a.2.winner ≠ z := by
      intro e
      subst z
      rw [Positive,(flags m v).2.1,neg] at posz
      contradiction
    exact False.elim (different vz _ ((mem_step m).mp (l.winner v)) mz diff
      (l.win_head.trans zero.symm))
  refine ⟨z,⟨⟨z,atHead,pz⟩,?_⟩,zero⟩
  intro k hk eq
  have inside : z ∈ ((row t (!d)).filter (posName t)).take k := by
    cases k with
    | zero => contradiction
    | succ => simp [hu,pz]
  cases d
  · exact eq.mem_iff.mpr inside
  · exact inside

theorem head_first (l : Layout s a.2 t d) (m : Move s a t) (v : Valid s)
    (neg : a.2.negWin = true) : First t (Active t) d a.2.winner := by
  intro i hi
  obtain ⟨mi,pi⟩ := hi.positive (m.valid v)
  have ne : a.2.winner ≠ i := by
    intro eq
    subst i
    rw [(flags m v).2.1,neg] at pi
    contradiction
  have diff := different (m.valid v) d ((mem_step m).mp (l.winner v)) mi ne
  have zero := l.win_head
  omega

theorem head_inner (l : Layout s a.2 t d) (m : Move s a t) (v : Valid s)
    (neg : a.2.negWin = true) (h : Shadow t) (no : ¬ BadOrder t d) :
    Inner t (!d) a.2.winner := by
  obtain ⟨b,hb,w,mw,nw,⟨r,first⟩,before⟩ := h
  obtain ⟨z,hz,zero⟩ := opp_head l m v neg hb.1
  rcases nondist d r with rfl | rfl
  · by_cases eq : a.2.winner = w
    · exact ⟨b,hb,by rw [eq]; exact before _⟩
    have mx := (mem_step m).mp (l.winner v)
    have lt := different (m.valid v) r mx mw eq
    have zx := l.win_head
    have nx : Neg t a.2.winner := (flags m v).2.1.trans neg
    exact Classical.byContradiction fun bad => no
      ⟨_,_,mx,mw,nx,nw,first,by omega,⟨b,hb,before _⟩,.inl bad⟩
  · have := first z hz
    omega

theorem entered (l : Layout s a.2 t d) (v : ∀ s, P s → Valid s) (hist : History P s L)
    (away : Away s L) (m : Move s a t) (pt : P t)
    (neg : a.2.negWin = true) (hit : ∃ i ∈ record L a, Active t i)
    (no : ¬ BadOrder t d) : a.2.isR = true ∧ Active t a.2.loser := by
  have sh := shadow v hist away m pt neg hit
  have vs := v _ hist.last
  have vt := m.valid vs
  obtain ⟨b,hb,before⟩ := head_inner l m vs neg sh no
  have near := l.precede vt neg
  have my := (mem_step m).mp (l.loser vs)
  cases z : a.2.negLoser with
  | true =>
    have r : a.2.isR = true := Bool.and_eq_true _ _ |>.mpr ⟨neg,z⟩
    refine ⟨r,?_⟩
    by_cases e : a.2.loser = b
    · exact e.symm ▸ hb
    have ne := different vt (!d) my (hb.positive vt).1 e
    exact before_active (d := !d) vt my ((m.forget vs).turns_positive r) hb (by omega)
  | false =>
    have sy : Active s a.2.loser :=
      m.active_head vs (.inr rfl) ((flags m vs).2.2.1.trans z)
    have ny : Neg t a.2.loser := by rw [Select.Neg,(flags m vs).2.2.2,neg,z]; rfl
    have bad : ¬ Active t a.2.loser :=
      fun act => Bool.noConfusion (ny.symm.trans (act.positive vt).2)
    obtain ⟨i,hi,ki⟩ := hit
    have old : i ∈ L := by simpa [record,Negative.Event.isR,z] using hi
    have solid := (active_solid vt).back m vs l bad
    have small := solid.before vs sy ⟨i,ki,away i old⟩ d
    have first : First t (Active t) d a.2.loser :=
      fun j hj => by rw [←l.wins,←l.wins]; exact small _ hj
    have mx := (mem_step m).mp (l.winner vs)
    have nx : Neg t a.2.winner := (flags m vs).2.1.trans neg
    have xy := different vt d mx my l.diff
    have zero := l.win_head
    have yb := different vt (!d) my (hb.positive vt).1 (fun e => bad (e.symm ▸ hb))
    exact False.elim (no ⟨_,_,mx,my,nx,ny,first,by omega,⟨b,hb,by omega⟩,.inr (by omega)⟩)

end Qwe.Rauzy.Return
