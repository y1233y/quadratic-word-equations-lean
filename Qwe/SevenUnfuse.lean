import Qwe.SevenFusePair

/-! §9. Expanding a displayed state replaces each directed edge by
the directed gaps through its hidden row. Reversal traverses these
gaps backwards. For the table of a cut this recovers the old frame. -/
namespace Qwe.Rauzy.Seven.Fuse
open Diagram

variable {F G : Frame} {D : Expansion} {x y : Point} {i : Nat} {m : Place} {t : State}

def forward (m : Place) (a b : Point) (g : Signed.Row) : Row → List Arc
  | [] => [(a,b,g)]
  | c::u => (a,entry m c,g) :: forward m (exit m c) b c.gap u

private theorem forward_last (m : Place) (a b : Point) (g : Signed.Row) (u : Row) (x : Cell) :
    forward m a b g (u ++ [x]) =
      forward m a (entry m x) g u ++ [(exit m x,b,x.gap)] := by
  induction u generalizing a g with
  | nil => rfl
  | cons c u ih => simp only [List.cons_append,forward,ih]

private theorem forward_both (m : Place) (a b : Point) (g : Signed.Row) (u : Row) :
    (both a (initial m b u) g ++ gaps m b u).Perm
      (forward m a b g u ++
        forward m b a (Contents.invert g u).first (Contents.invert g u).hidden) := by
  induction u generalizing a g with
  | nil => exact .rfl
  | cons c u ih =>
    simp only [initial,gaps,forward,Contents.invert,forward_last,List.cons_append,
      entry,exit,Bool.not_not,←List.append_assoc]
    apply List.Perm.cons
    exact (List.Perm.cons _ (ih (exit m c) c.gap)).trans (List.perm_append_comm (l₁ := [_]))

def splitArc (m : Place) (D : Expansion) (e : Arc) : List Arc :=
  let w := D.fill e.2.2
  forward m e.1 e.2.1 w.first w.hidden

private theorem split_both (m : Place) (D : Expansion) (a b : Point) (g : Signed.Row) :
    (both a (initial m b (D.fill g).hidden) (D.fill g).first ++
      gaps m b (D.fill g).hidden).Perm ((both a b g).flatMap (splitArc m D)) := by
  simp only [both,List.flatMap_cons,List.flatMap_nil,List.append_nil,splitArc,D.reverse]
  exact forward_both m a b _ _

theorem expand_initial (m : Place) (D : Expansion) (z : Point) (u : Row) :
    initial m z (expandRow D u) = initial m z u := by cases u <;> rfl

theorem expand_gaps (m : Place) (D : Expansion) (z : Point) (u : Row) :
    (gaps m z (expandRow D u)).Perm ((gaps m z u).flatMap (splitArc m D)) := by
  induction u with
  | nil => exact .rfl
  | cons c u ih =>
    rw [expandRow_cons,gaps_append,expand_initial,gaps,List.flatMap_append]
    exact (split_both m D (exit m c) (initial m z u) c.gap).append ih

private theorem split_old (m : Place) (A B : Contents) (l : List Arc) :
    (l.map arc).flatMap (splitArc m (table A B)) = l := by
  induction l with
  | nil => rfl
  | cons e l ih =>
    rw [List.map_cons,List.flatMap_cons,ih]
    simp [splitArc,arc,table_code,forward]

private theorem expand_cut {E tail : List Arc} {a b z : Point} {g h : Signed.Row}
    {s : Bool} {u : Row} {A B : Contents}
    (p : Splice E (m i false) (m i true) a b g h tail)
    (eq : (if s then B else A) = block i g h)
    (d : (gaps m z u).Perm (cutEdges s a b tail)) :
    (gaps m z (expandRow (table A B) u)).Perm E := by
  refine (expand_gaps m (table A B) z u).trans
    (((d.map (splitArc m (table A B))).flatten).trans ?_)
  rw [← List.flatMap_def,cutEdges,List.flatMap_append,split_old]
  have one := (split_both m (table A B) a b (slot s false)).symm
  have fill : (table A B).fill (slot s false) = block i g h := by
    rw [table_slot]
    exact eq
  rw [fill] at one
  have seg : ((both a b (slot s false)).flatMap (splitArc m (table A B))).Perm
      (both a (m i false) (Signed.bar g) ++ both (m i true) b h) := by
    simpa only [block,gaps,initial,List.append_nil,entry,exit,Bool.not_false] using one
  exact (seg.append_right tail).trans
    ((((both_reverse _ _ _).append_right _).append_right _).trans p)

/-- The matching identity for a cut holds even for states that repeat names. -/
theorem Cut.expand_display (p : Cut F x y i G D) (d : Displays G m t)
    (hx : m i false = x) (hy : m i true = y) : Displays F m (expandState D t) := by
  subst x y
  obtain ⟨a,b,c,e,g,h,j,k,u,v,up,dn,rfl,rfl⟩ := p.spec
  constructor
  · simp only [expandState,expand_initial]
    exact d.meet
  · exact expand_cut (s := false) up rfl d.top
  · exact expand_cut (s := true) dn rfl d.bottom

theorem Cut.display (p : Cut F x y i G D) (d : Displays G m t) (_v : Valid t)
    (_h : i ∉ names t.1) (hx : m i false = x) (hy : m i true = y) :
    Displays F m (expandState D t) :=
  p.expand_display d hx hy

end Qwe.Rauzy.Seven.Fuse
