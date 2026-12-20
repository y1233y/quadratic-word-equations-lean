import Qwe.MatchingTransport

/-!
# Backward transport of a display

The old initial point is still the entry of the old loser in the
endpoint assignment. Changing the winner's entry back to this point
reconstructs the earlier display, without reversing any directed move.
-/

namespace Qwe.Rauzy.Diagram

variable {F : Frame} {m : Place} {w l l' : Row} {x y : Cell} {s t : State}

private theorem reset {p : Point} :
    shift (shift m x p) x (entry m x) = m := by
  funext i d
  by_cases h : i = x.name ∧ d = x.sign
  · obtain ⟨rfl,rfl⟩ := h
    simp [shift,entry]
  · simp [shift,h]

private theorem rewind (h : Displays F m (x::w,l'))
    (valid : Valid (x::w,y::l)) (win : Win (x::w) (y::l) l') (diff : x.name ≠ y.name)
    (ok : Distinct (x::w,l')) :
    ∃ n, Displays F n (x::w,y::l) := by
  let n := shift m x (entry m y)
  have e : initial n F.root (x::w) = initial n F.root (y::l) := by
    change entry (shift m x (entry m y)) x = entry (shift m x (entry m y)) y
    rw [shifted_entry]
    simp [entry,shift,Ne.symm diff]
  have u := win_advance win valid e
  let p := initial n F.root l
  have back : p = entry m x := by
    have eq : initial (shift n x p) F.root l' = p := u.meet
    have k : entry m x = initial m F.root l' := h.meet
    obtain ⟨i,j,a,b,top,bot,ne⟩ := ok
    change names (x::w) = i :: a at top
    change names l' = j :: b at bot
    cases l' with
    | nil => contradiction
    | cons c cs =>
      have hx : c.name ≠ x.name := fun f =>
        ne ((List.cons.inj top).1.symm.trans (f.symm.trans (List.cons.inj bot).1))
      exact eq.symm.trans ((show initial (shift n x p) F.root (c::cs) =
        initial m F.root (c::cs) from by simp [initial,entry,shift,n,hx]).trans k.symm)
  have adv : advance n F.root (x::w) (y::l) = m := by
    change shift n x p = m
    rw [back]
    exact reset
  rw [adv] at u
  exact ⟨n,e,u.retained ▸ h.top,u.changed.symm.trans h.bottom⟩

theorem win_back (h : Displays F m (w,l')) (v : Valid (w,l)) (win : Win w l l')
    (ok : Distinct (w,l')) : ∃ n, Displays F n (w,l) := by
  cases win with
  | pos diff => exact rewind h v (.pos diff) diff ok
  | neg diff => exact rewind h v (.neg diff) diff ok

theorem turn_back {b : Bool} (h : Displays F m t) (v : Valid s) (d : Turn s b t) :
    ∃ n, Displays F n s := by
  cases d with
  | top win ok => exact win_back h v win ok
  | bottom win ok =>
    obtain ⟨x,y,u,w,hx,hy,ne⟩ := ok
    obtain ⟨n,e⟩ := win_back h.swap ⟨v.2.nodup v.1,v.2.symm⟩ win
      ⟨y,x,w,u,hy,hx,ne.symm⟩
    exact ⟨n,e.swap⟩

theorem path_back {as : List Act} (h : Displays F m t) (v : Valid s) (p : Path s as t) :
    ∃ n, Displays F n s := by
  induction p with
  | nil => exact ⟨m,h⟩
  | cons a _ ih =>
    obtain ⟨_,d⟩ := ih h (a.valid v)
    exact turn_back d v a.1

def pull (m : Place) (f : Nat → Nat) (d : Nat → Bool) : Place :=
  fun i b => m (f i) (b != d i)

private theorem initial_pull (m : Place) (f : Nat → Nat) (d : Nat → Bool) (z : Point) (u : Row) :
    initial (pull m f d) z u = initial m z (u.map (paint f d)) := by
  cases u <;> rfl

private theorem gaps_pull (m : Place) (f : Nat → Nat) (d : Nat → Bool) (z : Point) (u : Row) :
    gaps (pull m f d) z u = gaps m z (u.map (paint f d)) := by
  induction u with
  | nil => rfl
  | cons x u ih =>
    rw [List.map_cons,gaps,gaps,initial_pull,ih]
    have eq : exit (pull m f d) x = exit m (paint f d x) := by
      unfold exit paint pull
      cases x.sign <;> cases d x.name <;> simp
    rw [eq]
    rfl

theorem Displays.equivalent (h : Displays F m s) (e : Equivalent s t) :
    ∃ n, Displays F n t := by
  obtain ⟨f,d,_,_,rfl⟩ := e.symm
  exact ⟨pull m f d, (initial_pull _ _ _ _ _).trans
      (h.meet.trans (initial_pull _ _ _ _ _).symm),
    by rw [gaps_pull]; exact h.top,by rw [gaps_pull]; exact h.bottom⟩

end Qwe.Rauzy.Diagram
