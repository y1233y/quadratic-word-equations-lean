import Qwe.SevenFuse
import Qwe.SevenSplice

/-! Delete one noninitial name. The gaps on either side of its occurrence
become one directed label in each row. The label orientation records
which endpoint was traversed first. -/
namespace Qwe.Rauzy.Seven.Fuse
open Parity Diagram

variable {i : Nat} {u v : Row} {m : Place} {z : Point} {l : Tag}
  {E : List Arc} {s : Bool}

def block (i : Nat) (gx gy : Signed.Row) : Contents :=
  ⟨Signed.bar gx,[⟨i,false,gy⟩]⟩

def shorten (s : Bool) (p q : Cell) (u v : Row) :=
  u.map mark ++ {p with gap := slot s q.sign} :: v.map mark

def cutEdges (s : Bool) (a b : Point) (tail : List Arc) :=
  both a b (slot s false) ++ tail.map arc

structure RowCut (l : Tag) (s : Bool) (m : Place) (z : Point) (E : List Arc)
    (i : Nat) (r w : Row) (a b : Point) (gx gy : Signed.Row) (tail : List Arc) : Prop where
  old : Splice E (m i false) (m i true) a b gx gy tail
  new : (gaps m z w).Perm (cutEdges s a b tail)
  head : initial m z w = initial m z r
  nd : (tags (tag l) w).Nodup
  support : (names r).Perm (i :: names w)
  bare : ((r.filter (fun x => x.name != i)).map blankCell) = w.map blankCell
  restore : ∀ A B, (if s then B else A) = block i gx gy → expandRow (table A B) w = r

private theorem previous (h : i ∈ names u) (ne : i ≠ (names u).headD 0) :
    ∃ a b p q, u = a ++ p :: q :: b ∧ q.name = i := by
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp h
  obtain ⟨xs,ys,rfl⟩ := List.append_of_mem hq
  cases e : xs.reverse with
  | nil =>
    have eq : xs = [] := by simpa using congrArg List.reverse e
    subst xs
    exact False.elim (ne rfl)
  | cons x t =>
    have eq : xs = t.reverse ++ [x] := by simpa using congrArg List.reverse e
    exact ⟨t.reverse,ys,x,q,by simp [eq],rfl⟩

private theorem twice_front {α : Type} (a b c : List α) :
    (a ++ (b ++ c)).Perm (b ++ (a ++ c)) := by
  rw [←List.append_assoc,←List.append_assoc]
  exact List.perm_append_comm.append_right _

private theorem raw (p q : Cell) (h : (gaps m z (u ++ p::q::v)).Perm E) :
    Splice E (entry m q) (exit m q) (exit m p) (initial m z v) (Signed.bar p.gap) q.gap
      (gaps m (entry m p) u ++ gaps m z v) := by
  rw [gaps_append,gaps,gaps] at h
  change (gaps m (entry m p) u ++ (both (exit m p) (entry m q) p.gap ++
    (both (exit m q) (initial m z v) q.gap ++ gaps m z v))).Perm E at h
  rw [←List.append_assoc (both ..)] at h
  exact (((both_reverse _ _ _).append_right _).append_right _).trans
    ((twice_front ..).trans h)

private theorem short_gaps (p q : Cell) :
    (gaps m z (shorten s p q u v)).Perm
      (both (exit m p) (initial m z v) (slot s q.sign) ++
        (gaps m (entry m p) u ++ gaps m z v).map arc) := by
  rw [shorten,gaps_append,gaps,initial_mark,gaps_mark,gaps_mark,List.map_append]
  exact twice_front _ _ _

private theorem short_blank (p q : Cell) (nd : (names (u ++ p :: q :: v)).Nodup) :
    ((u ++ p :: q :: v).filter (fun x => x.name != q.name)).map blankCell =
      (shorten s p q u v).map blankCell := by
  have perm : (names (u ++ p::q::v)).Perm (q.name :: names (u ++ p::v)) := by
    simp only [names,List.map_append,List.map_cons]
    exact (List.Perm.append_left _ (.swap ..)).trans List.perm_middle
  have miss := (List.nodup_cons.mp (perm.nodup nd)).1
  simp only [names,List.map_append,List.map_cons,List.mem_append,List.mem_cons,not_or] at miss
  have left : u.filter (fun x => x.name != q.name) = u := List.filter_eq_self.mpr
    fun _ h => bne_iff_ne.mpr (fun e => miss.1 (e ▸ List.mem_map_of_mem h))
  have right : v.filter (fun x => x.name != q.name) = v := List.filter_eq_self.mpr
    fun _ h => bne_iff_ne.mpr (fun e => miss.2.2 (e ▸ List.mem_map_of_mem h))
  simp only [List.filter_append,List.filter_cons,left,right,bne_self_eq_false,
    Bool.false_eq_true,ite_false,bne_iff_ne,ite_eq_left (Ne.symm miss.2.1),shorten,
    List.map_append,List.map_cons,blank_mark]
  rfl

private theorem short_nd (p q : Cell) (nd : (tags l (u ++ p :: q :: v)).Nodup) :
    (tags (tag l) (shorten s p q u v)).Nodup := by
  have perm : (tags l (u ++ p::q::v)).Perm
      (l p.gap :: l q.gap :: (tags l u ++ tags l v)) := by
    simp only [tags,List.map_append,List.map_cons]
    exact List.perm_middle.trans (.cons _ List.perm_middle)
  have rest := (List.nodup_cons.mp (List.nodup_cons.mp (perm.nodup nd)).2).2
  have good : (0 :: (tags l u ++ tags l v).map Nat.succ).Nodup := by
    rw [List.nodup_cons]
    exact ⟨by simp,List.Pairwise.map _ (fun _ _ ne eq => ne (Nat.succ.inj eq)) rest⟩
  rw [List.map_append] at good
  have eq : tags (tag l) (shorten s p q u v) =
      tags (tag l) (u.map mark) ++ 0 :: tags (tag l) (v.map mark) := by
    simp only [shorten,tags,List.map_append,List.map_cons,tag_slot]
  rw [eq,tags_mark,tags_mark]
  exact List.perm_middle.symm.nodup good

private theorem short_names (p q : Cell) :
    (names (u ++ p::q::v)).Perm (q.name :: names (shorten s p q u v)) := by
  have keep (a : Row) : names (a.map mark) = names a := by rw [names,List.map_map]; rfl
  simp only [shorten,names,List.map_append,List.map_cons]
  change (names u ++ p.name :: q.name :: names v).Perm
    (q.name :: (names (u.map mark) ++ p.name :: names (v.map mark)))
  rw [keep,keep]
  exact (List.Perm.append_left _ (.swap ..)).trans List.perm_middle

private theorem restore (p q : Cell) (A B : Contents) (gx gy : Signed.Row)
    (h : (if s then B else A) = block q.name gx gy)
    (eq : (if q.sign then (block q.name gx gy).rev else block q.name gx gy) =
      ⟨p.gap,[q]⟩) :
    expandRow (table A B) (shorten s p q u v) = u ++ p::q::v := by
  rw [shorten,expandRow_append,expand_mark,expandRow_cons,expand_mark]
  have fill := table_slot A B s q.sign
  dsimp only at fill
  rw [h,eq] at fill
  simp [enlarge,fill]

theorem cut_row (s : Bool) (nd : (names u).Nodup) (nt : (tags l u).Nodup)
    (h : i ∈ names u) (ne : i ≠ (names u).headD 0) (d : (gaps m z u).Perm E) :
    ∃ w a b gx gy tail, RowCut l s m z E i u w a b gx gy tail := by
  obtain ⟨a,b,p,q,rfl,rfl⟩ := previous h ne
  have start : initial m z (shorten s p q a b) = initial m z (a ++ p::q::b) := by
    cases a <;> rfl
  have raw' := raw p q d
  have gap := short_gaps (s := s) (m := m) (z := z) (u := a) (v := b) p q
  cases sign : q.sign
  · refine ⟨_,exit m p,initial m z b,Signed.bar p.gap,q.gap,(gaps m (entry m p) a ++ gaps m z b),?_,?_,start,short_nd _ _ nt,
      short_names _ _,short_blank _ _ nd,?_⟩
    · simpa only [entry,exit,sign,Bool.not_false] using raw'
    · rw [sign] at gap
      exact gap
    · intro A B same
      refine restore _ _ _ _ _ _ same ?_
      rcases q with ⟨x,b,g⟩
      change b = false at sign
      subst b
      simp [block]
  · refine ⟨_,initial m z b,exit m p,q.gap,Signed.bar p.gap,(gaps m (entry m p) a ++ gaps m z b),?_,?_,start,short_nd _ _ nt,
      short_names _ _,short_blank _ _ nd,?_⟩
    · simpa only [entry,exit,sign,Bool.not_true] using raw'.swap
    · rw [sign] at gap
      exact gap.trans ((both_reverse _ _ (slot s false)).append_right _)
    · intro A B same
      refine restore _ _ _ _ _ _ same ?_
      rcases q with ⟨x,b,g⟩
      change b = true at sign
      subst b
      simp [block,Contents.rev,Contents.invert]

end Qwe.Rauzy.Seven.Fuse
