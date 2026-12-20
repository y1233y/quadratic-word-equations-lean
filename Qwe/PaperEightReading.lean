import Qwe.PaperEightLabels

/-! Passing the signed reading check produces two *specified* ports
of one displayed state. All labels remain fixed during comparison. -/
namespace Qwe.Rauzy.EightPairs.Panel
open Qwe.PaperExchange Qwe.PaperExchange.Overlap Diagram Seven Parity Select Promote

variable {s : State} {u i k : Nat} {w : Sample} {g : Overlap.Table}

private theorem rows_ok (h : checkRows s = true) : Proper s := by
  have ⟨ok,hs⟩ := (Bool.and_eq_true _ _).mp h
  obtain ⟨nd,pm,len⟩ := of_decide_eq_true ok
  have valid : Valid s := ⟨nd,pm⟩
  have ir : Irred s := by
    intro j pos lt
    have a := List.all_eq_true.mp hs j (List.mem_range.mpr lt)
    exact of_decide_eq_true ((Bool.or_eq_true _ _).mp a |>.resolve_left
      (fun e => (Nat.ne_of_gt pos) (beq_iff_eq.mp e)))
  have a : 0 < (names s.1).length := by simp [names]; omega
  have b : 0 < (names s.2).length := by rw [←pm.length_eq]; exact a
  have diff := ir 1 (by decide) len
  refine ⟨valid,?_,ir⟩
  unfold Distinct Negative.Distinct forget strip
  dsimp only
  cases l : names s.1 with
  | nil => rw [l] at a; contradiction
  | cons x xs =>
    cases r : names s.2 with
    | nil => rw [r] at b; contradiction
    | cons y ys =>
      rw [l,r] at diff
      exact ⟨x,y,xs,ys,rfl,rfl,fun eq => diff (by subst y; exact .rfl)⟩

structure Deletion (k u : Nat) (w : Sample) : Prop where
  admissible : Admissible k (pairOf u)
  data : ∃ i, Other (state k w) i ∧ pin w i false = (pairOf u).1 ∧
    pin w i true = (pairOf u).2 ∧ Proper (eraseOne (state k w) i) ∧
    Base (eraseOne (state k w) i)

private theorem deletion (a : Admissible k (pairOf u))
    (h : checkErase (state k w) w u i = true) : Deletion k u w := by
  simp only [checkErase,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at h
  obtain ⟨⟨⟨other,x,y⟩,v⟩,first,second,m,n,neg,neg',up,down⟩ := h
  exact ⟨a,i,other,x,y,rows_ok v,w.a,w.b,first,second,m,n,neg,neg',up,down⟩

/-- The parent and the child use the same code. The slots identify
the individual oriented gaps in the signed reading of that code. -/
structure Reading (g : Overlap.Table) (u : Nat) (w : Sample) : Prop where
  depth : g.d u ≤ 8
  overlap : checkEdge g w = true
  row : Trace.Good (frame g.k) (place w) (state g.k w)
  numbered : Numbered.Coordinates (frame g.k) num (place w) (state g.k w) true w.code
  proper : Proper (state g.k w)
  tags : Parity.Unique slotTag slotTag (state g.k w)
  side : I slotTag slotTag (state g.k w) = g.color u
  own : Deletion g.k u w
  parent : g.d u ≠ 0 → Deletion g.k (g.prev u) w

theorem reading (lo : 2 ≤ g.k) (hi : g.k ≤ 8) (pass : test g u w = true) :
    Reading g u w := by
  simp only [test,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,decide_eq_true_eq] at pass
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨depth,ad,bd⟩,route⟩,edge⟩,display⟩,va⟩,left⟩,right⟩,uniq⟩,par⟩ := pass
  have a := deletion ad left
  have b := deletion bd right
  have valid := rows_ok va
  simp only [checkReading,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq,List.all_eq_true] at display
  obtain ⟨⟨⟨⟨meet,t⟩,d⟩,x⟩,m⟩ := display
  refine ⟨depth,edge,⟨regular _ lo hi,⟨meet,t,d⟩,valid.1,valid.2.1⟩,⟨x,m⟩,
    valid,uniq,(I_eq _ _ valid.1).trans par,?_,?_⟩
  · rcases route with ⟨e,_⟩|⟨e,_⟩
    · exact e.symm ▸ a
    · exact e.symm ▸ b
  intro ne
  rcases route with ⟨_,r⟩|⟨_,r⟩
  · rw [r.resolve_left ne]; exact b
  · rw [r.resolve_left ne]; exact a

variable {F : Frame} {p : Nat → Point} {l r : Tag}

def real (F : Frame) (p : Nat → Point) (k : Nat) (w : Sample) :=
  expandState (words F p) (state k w)

theorem Reading.full (a : Reading g u w) (F : Frame) (p : Nat → Point) :
    Proper (real F p g.k w) :=
  (Bare.of_blank (unchanged F p _)).proper a.proper

theorem Reading.shown (a : Reading g u w) (c : Coordinates F 8 g.k p)
    (reg : Regular F) (rev : Reversible F) (lo : 2 ≤ g.k) (hi : g.k ≤ 8) :
    Displays F (relocate p (place w)) (real F p g.k w) :=
  transport lo hi reg rev c a.row.dis

/-- Verify membership of the deleted state in Q on its own
seven-name diagram, with that pair's actual endpoints. -/
theorem Reading.port {v : Nat} (a : Reading g u w) (c : Coordinates F 8 g.k p)
    (reg : Regular F) (rev : Reversible F) (lo : 2 ≤ g.k) (hi : g.k ≤ 8)
    (uniq : Parity.Unique l r (real F p g.k w)) (pick : Deletion g.k v w) :
    Port F (p (pairOf v).1) (p (pairOf v).2) (real F p g.k w) := by
  obtain ⟨i,o,x,y,proper,base⟩ := pick.data
  have pos := positions F p _ i o
  have ds := a.shown c reg rev lo hi
  have px : relocate p (place w) i false = p (pairOf v).1 := congrArg p x
  have py : relocate p (place w) i true = p (pairOf v).2 := congrArg p y
  obtain ⟨t,G,D,cut,du,_,_,blanked,_⟩ := Fuse.project (a.full F p) ds uniq pos
  rw [px,py] at cut
  obtain ⟨_,coords⟩ := c.seven reg rev lo hi pick.admissible cut
  have bare := Bare.of_blank ((erased F p (state g.k w) i).trans blanked)
  obtain ⟨_,numbered⟩ := Numbering.of_bare proper.1 bare
  have bb := (Emb.numbered numbered proper).base proper base
  have q := coords.base (cut.regular reg) du (bare.proper proper) bb
  exact ⟨_,_,false,ds,pos,q.of_blank blanked.symm,px,py⟩

theorem Reading.parity {v} {z : Sample} (a : Reading g u w) (b : Reading g v z)
    (both : PairOn l r (real F p g.k w) (real F p g.k z)) :
    I l r (real F p g.k w) = I l r (real F p g.k z) ↔ g.color u = g.color v := by
  have small : PairOn slotTag slotTag (state g.k w) (state g.k z) :=
    ⟨a.proper,b.proper,slot_stable,slot_stable,a.tags,b.tags,
     ⟨_,_,_,a.row.reg,a.row.dis,b.row.dis⟩⟩
  have ns : (names (state g.k w).1).Perm (names (state g.k z).1) := .rfl
  have red := small.reduction_any (words F p) ns
  rw [←a.side,←b.side]
  exact equal_iff small.first.1 small.second.1 both.first.1 both.second.1
    small.left both.left both.right both.stable both.stable' red.common

end Qwe.Rauzy.EightPairs.Panel
