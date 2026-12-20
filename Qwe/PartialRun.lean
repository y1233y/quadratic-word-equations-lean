import Qwe.CheckpointDefs

/-! In a portion with no intermediate checkpoint there is no change
of winning side. This applies even when a gap contains a constant or
a variable which also occurs in a different equation. -/
namespace Qwe.Signed

variable {e f g : Eqn} {sys : Sys} {a b : Bool}

def orient (a : Bool) (e : Eqn) := if a then e.swap else e

private def Starts (e : Eqn) : Prop :=
  ∃ (x : Nat) (b : Bool) (u : Row) (y : Token) (v : Row), e = ((.var x,b)::u,y::v) ∧ y.1 ≠ .var x ∧ 0 < count x e.2

private theorem orient_flip (a : Bool) (e : Eqn) : orient (!a) e.swap = orient a e := by
  cases a <;> rfl

private theorem start (m : Transfer e f) : ∃ a, Starts (orient a e) ∧ SideBlock a e f := by
  induction m with
  | @positive x b y u v w h _ _ _ =>
    refine ⟨false,⟨x,b,u,y,_,rfl,h,?_⟩,show TopBlock _ _ from
      ⟨x,b,u,rfl,rfl,[y],v,w,b,rfl,by simp⟩⟩
    simp only [orient,Bool.false_eq_true,↓reduceIte,count_cons,count_append,bit]
    omega
  | @negative x b y u v w h _ _ _ =>
    refine ⟨false,⟨x,b,u,y,_,rfl,h,?_⟩,show TopBlock _ _ from
      ⟨x,b,u,rfl,rfl,[y],v,w,!b,rfl,by simp [bar]⟩⟩
    simp only [orient,Bool.false_eq_true,↓reduceIte,count_cons,count_append,bit]
    omega
  | flip _ ih =>
    obtain ⟨b,h,g⟩ := ih
    exact ⟨!b,by rwa [orient_flip],g.flip⟩

theorem Ready.flip (h : Ready e) : Ready e.swap := by
  obtain ⟨x,y,b,d,u,v,rfl,ne,hx,hy⟩ := h
  exact ⟨y,x,d,b,v,u,rfl,Ne.symm ne,hy,hx⟩

private theorem switch (h : TopBlock e f) (g : Starts f.swap) : Ready f := by
  obtain ⟨x,b,u,hx,hf,bl⟩ := h
  obtain ⟨y,c,v,z,w,eq,d,hy⟩ := g
  have L : f.1 = z::w := congrArg Prod.snd eq
  have R : f.2 = (.var y,c)::v := congrArg Prod.fst eq
  obtain ⟨rfl,rfl⟩ := List.cons.inj (L.symm.trans (hf.trans hx))
  refine ⟨x,y,b,c,w,v,Prod.ext (hf.trans hx) R,fun he => d (congrArg _ he),?_,hy⟩
  rw [← bl.count]
  obtain ⟨d,p,w,r,hq,_⟩ := bl
  rw [hq]
  simp only [count_append,count_cons,bit,↓reduceIte]
  omega

theorem Chunk.segment (h : Chunk e f) : Segment e f := by
  induction h with
  | one m => exact .cons m (.refl _)
  | cons m _ _ ih => exact .cons m ih

private theorem chunk_start (h : Chunk e f) (bal : Balanced (e::sys)) :
    ∃ a, Starts (orient a e) ∧ SideBlock a e f := by
  induction h with
  | one m => exact start m
  | cons m no _ ih =>
    obtain ⟨a,first,A⟩ := start m
    obtain ⟨b,second,B⟩ := ih (m.balanced bal)
    have eq : a = b := by
      cases a <;> cases b
      · rfl
      · exact False.elim (no (switch A second))
      · exact False.elim (no (switch A.flip second).flip)
      · rfl
    subst b
    exact ⟨a,first,A.trans B bal⟩

theorem Chunk.block (h : Chunk e f) (bal : Balanced (e::sys)) : ∃ b, SideBlock b e f := by
  obtain ⟨a,_,A⟩ := chunk_start h bal
  exact ⟨a,A⟩

theorem Chunk.piece (h : Chunk e f) (bal : Balanced (e::sys)) : AtMostOne (e::sys) (f::sys) := by
  obtain ⟨a,A⟩ := h.block bal
  exact A.piece bal

inductive Legs : Eqn → Eqn → Prop where
  | last {e f : Eqn} : Chunk e f → Legs e f
  | join {e g f : Eqn} : Chunk e g → Ready g → Legs g f → Legs e f

theorem Legs.pre (m : Transfer e g) (tail : Legs g f) : Legs e f := by
  by_cases hb : Ready g
  · exact .join (.one m) hb tail
  cases tail with
  | last h => exact .last (.cons m hb h)
  | join h r l => exact .join (.cons m hb h) r l

theorem Segment.legs (p : Segment e f) : e = f ∨ Legs e f := by
  induction p with
  | refl => exact Or.inl rfl
  | cons m _ ih =>
    rcases ih with rfl | l
    · exact Or.inr (.last (.one m))
    · exact Or.inr (l.pre m)

theorem order_span (e : Eqn) : (order e e.1).length ≤ span e :=
  Nat.le_trans (List.length_filterMap_le _ _) (Nat.le_add_right ..)

theorem potential_span (e : Eqn) : potential e ≤ span e := by
  unfold potential prefixPotential
  apply Nat.le_trans List.countP_le_length
  simpa using order_span e

theorem Rep.size {s : Rauzy.State} (h : Rep e s) : s.1.length ≤ span e := by
  simpa [h.left,Rauzy.names] using order_span e

theorem Rep.value {s : Rauzy.State} (h : Rep e s) : potential e =
    prefixPotential (Rauzy.names s.1) (Rauzy.names s.2) := by
  rw [potential,h.left,h.right]

end Qwe.Signed
