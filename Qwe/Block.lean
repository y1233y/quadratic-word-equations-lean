import Qwe.SignedShape
/-! A run with one fixed winner can be replaced by a single visible
block, including when there have been whole rotations. -/
namespace Qwe.Signed
abbrev Eqn := Row × Row
variable {x : Nat} {b c : Bool} {u v w d a q r : Row} {s : Sys}

def Block (x : Nat) (b : Bool) (a q : Row) : Prop :=
  ∃ (d v w : Row) (c : Bool), a = (d ++ v) ++ (.var x,c) :: w ∧
    q = if b = c then (v ++ d) ++ (.var x,c) :: w
        else v ++ (.var x,c) :: (bar d ++ w)

def TopBlock (e f : Eqn) : Prop :=
  ∃ (x : Nat) (b : Bool) (u : Row),
    e.1 = (.var x,b)::u ∧ f.1 = e.1 ∧ Block x b e.2 f.2
def SideBlock (side : Bool) (e f : Eqn) :=
  if side then TopBlock e.swap f.swap else TopBlock e f

private theorem count_flip (x : Nat) (d : Row) : count x (bar d) = count x d := by
  induction d with
  | nil => rfl
  | cons y d ih =>
    rw [show bar (y::d) = bar d ++ [(y.1,!y.2)] by simp [bar]]
    simp [ih,bit,Nat.add_comm]

theorem Block.count (h : Block x b a q) (i : Nat) : Signed.count i a = Signed.count i q := by
  obtain ⟨d,v,w,c,rfl,rfl⟩ := h
  split <;> simp only [count_append,count_cons,count_flip] <;> omega

theorem TopBlock.balanced {e f : Eqn} (h : TopBlock e f) (bal : Balanced (e :: s)) :
    Balanced (f :: s) := by
  obtain ⟨_,_,_,_,eq,bl⟩ := h
  apply balanced_of_bounds
  intro i
  simpa only [L_cons,R_cons,eq,bl.count i] using bal.bounds i

theorem SideBlock.balanced {e f : Eqn} {side : Bool} (h : SideBlock side e f)
    (bal : Balanced (e :: s)) : Balanced (f :: s) := by
  cases side
  · exact TopBlock.balanced h bal
  · have g : Balanced (f.swap :: flipAll s) := TopBlock.balanced h bal.flip
    simpa using g.flip

theorem Block.piece (m : Block x b a q) (bal : Balanced (((.var x,b)::u,a)::s)) :
    AtMostOne (((.var x,b)::u,a)::s) (((.var x,b)::u,q)::s) := by
  obtain ⟨d,v,w,c,rfl,rfl⟩ := m
  by_cases nonempty : d = []
  · subst d
    split <;> simp only [List.nil_append,List.append_nil,show bar ([] : Row) = [] from rfl] <;>
      exact .skip _
  apply AtMostOne.one
  obtain ⟨hu,hl,h⟩ := winner_bounds bal
  simp only [count_append,count_cons,bit,↓reduceIte] at h
  have hd : Free x d := (zero_iff_free ..).mp (by omega)
  have hv : Free x v := (zero_iff_free ..).mp (by omega)
  have hw : Free x w := (zero_iff_free ..).mp (by omega)
  have hs := free_of_zero hl (by omega)
  rw [List.append_assoc]
  split
  next eq => subst c; exact Piece.positive nonempty hd ((zero_iff_free ..).mp hu) hv hw hs
  next ne =>
    have : c = !b := by cases c <;> cases b <;> simp_all only [not_true_eq_false,Bool.not_false,Bool.not_true]
    subst c
    exact Piece.negative nonempty hd ((zero_iff_free ..).mp hu) hv hw hs

theorem TopBlock.piece {e f : Eqn} (m : TopBlock e f) (bal : Balanced (e::s)) :
    AtMostOne (e::s) (f::s) := by
  rcases e with ⟨e,a⟩
  rcases f with ⟨f,q⟩
  obtain ⟨x,b,u,rfl,rfl,h⟩ := m
  exact h.piece bal

theorem SideBlock.piece {e f : Eqn} {side : Bool} (m : SideBlock side e f)
    (bal : Balanced (e::s)) : AtMostOne (e::s) (f::s) := by
  cases side
  · exact TopBlock.piece m bal
  · have h : AtMostOne (e.swap::flipAll s) (f.swap::flipAll s) := TopBlock.piece m bal.flip
    have rev : AtMostOne (flipAll (e.swap::flipAll s)) (flipAll (f.swap::flipAll s)) := by
      generalize e.swap::flipAll s = r, f.swap::flipAll s = t at h ⊢
      cases h with
      | skip => exact .skip _
      | one p => exact .one p.mirror
    simpa using rev

private theorem split_unique {p z : Row} (hp : count x p = 0) (hq : count x q = 0)
    (eq : p ++ (.var x,b) :: w = q ++ (.var x,c) :: z) :
    p = q ∧ b = c ∧ w = z := by
  have aux {p q w z : Row} {b c : Bool} (hq : count x q = 0) (d : Row)
      (h : q = p ++ d) (e : (.var x,b) :: w = d ++ (.var x,c) :: z) :
      p = q ∧ b = c ∧ w = z := by
    subst q
    cases d with
    | nil => simpa using e
    | cons y ys =>
      obtain ⟨rfl,_⟩ := List.cons.inj e.symm
      simp [bit] at hq
  rcases List.append_eq_append_iff.mp eq with ⟨d,h,e⟩|⟨d,h,e⟩
  · exact aux hq d h e
  · obtain ⟨rfl,rfl,rfl⟩ := aux hp d h e
    exact ⟨rfl,rfl,rfl⟩

theorem Block.trans (h : Block x b a q) (j : Block x b q r)
    (lo : Signed.count x q ≤ 1) : Block x b a r := by
  obtain ⟨d,v,w,c,rfl,rfl⟩ := h
  obtain ⟨e,p,z,t,eq,rfl⟩ := j
  have hq := lo
  rw [eq] at hq
  simp only [count_append,count_cons,bit,↓reduceIte] at hq
  split at eq
  next same =>
    rw [ite_eq_left same] at lo
    simp only [count_append,count_cons,bit,↓reduceIte] at lo
    obtain ⟨rot,rfl,rfl⟩ := split_unique (by rw [count_append]; omega)
      (by rw [count_append]; omega) eq
    rw [ite_eq_left same]
    rcases List.append_eq_append_iff.mp rot with ⟨j,h,h'⟩|⟨j,h,h'⟩
    · refine ⟨j,p ++ v,w,c,?_,?_⟩ <;> simp [h,h',same]
    · refine ⟨d ++ e,j,w,c,?_,?_⟩ <;> simp [h,h',same]
  next diff =>
    rw [ite_eq_right diff] at lo
    simp only [count_append,count_cons,bit,↓reduceIte] at lo
    obtain ⟨rot,rfl,rfl⟩ := split_unique (by omega) (by rw [count_append]; omega) eq
    exact ⟨d ++ e,p,w,c,by simp [rot],by simp [bar_append,diff]⟩

theorem TopBlock.trans {e f g : Eqn} (h : TopBlock e f) (j : TopBlock f g)
    (bal : Balanced (e::s)) : TopBlock e g := by
  have bf := h.balanced bal
  obtain ⟨x,b,u,hx,e1,bl⟩ := h
  obtain ⟨y,c,v,hy,e2,br⟩ := j
  have eq := hy.symm.trans (e1.trans hx)
  simp only [List.cons.injEq,Prod.mk.injEq,Sym.var.injEq] at eq
  obtain ⟨⟨rfl,rfl⟩,rfl⟩ := eq
  have cap := bf.bounds y
  rw [R_cons] at cap
  exact ⟨_,_,_,hx,e2.trans e1,bl.trans br (by omega)⟩

theorem SideBlock.trans {e f g : Eqn} {side : Bool}
    (h : SideBlock side e f) (j : SideBlock side f g)
    (bal : Balanced (e::s)) : SideBlock side e g := by
  cases side
  · exact TopBlock.trans h j bal
  · exact TopBlock.trans (e := e.swap) (f := f.swap) (g := g.swap) h j
      (s := flipAll s) bal.flip

theorem SideBlock.flip {e f : Eqn} {side : Bool}
    (h : SideBlock side e f) : SideBlock (!side) e.swap f.swap := by
  cases side <;> exact h

theorem Transfer.side {e f : Eqn} (m : Transfer e f) : ∃ side, SideBlock side e f := by
  induction m with
  | @positive x b y u v w _ _ _ _ =>
    exact ⟨false,show TopBlock _ _ from
      ⟨x,b,u,rfl,rfl,[y],v,w,b,rfl,by simp⟩⟩
  | @negative x b y u v w _ _ _ _ =>
    exact ⟨false,show TopBlock _ _ from
      ⟨x,b,u,rfl,rfl,[y],v,w,!b,rfl,by simp [bar]⟩⟩
  | flip _ ih =>
    obtain ⟨b,h⟩ := ih
    exact ⟨_,h.flip⟩
end Qwe.Signed
