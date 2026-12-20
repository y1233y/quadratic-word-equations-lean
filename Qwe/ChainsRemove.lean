import Qwe.ChainsMerge
import Qwe.ChainsFrame

/-! The two directed copies of a parallel edge are precisely the
arcs removed by contracting the adjacent variables. -/
namespace Qwe.Rauzy.Chains.Merge
open Diagram

variable {s : State} {m n : Place} {F : Frame} {x y c : Cell}
  {u w p q : Row} {a b z : Point} {g h k : Signed.Row} {d : Bool}

def fuse (m : Place) (x y : Cell) : Place :=
  fun i sign => if i = y.name then (if sign then exit m y else entry m x) else m i sign

private theorem stable (m : Place) (x y : Cell) (absent : y.name ∉ names u) (z : Point) :
    initial (fuse m x y) z u = initial m z u ∧ gaps (fuse m x y) z u = gaps m z u := by
  induction u with
  | nil => exact ⟨rfl,rfl⟩
  | cons t u ih =>
    have ne : t.name ≠ y.name := fun e => absent (List.mem_cons.mpr (.inl e.symm))
    obtain ⟨p,q⟩ := ih (fun e => absent (List.mem_cons_of_mem _ e))
    rw [gaps,gaps,p,q]
    simp [initial,entry,exit,fuse,ne]

private theorem initial_cat (m : Place) (z : Point) (u v : Row) :
    initial m z (u ++ v) = initial m (initial m z v) u := by
  cases u <;> rfl

private theorem slide {α : Type} (x y z : List α) : (x ++ (y ++ z)).Perm (y ++ (x ++ z)) := by
  rw [←List.append_assoc,←List.append_assoc]
  exact (List.perm_append_comm ..).append_right _

private theorem cut (x y : Cell) (z : Point) {u w : Row} {i j c : Cell} (m : Place)
    (e : entry (fuse m x y) c = entry m i) (f : exit (fuse m x y) c = exit m j)
    (l : c.gap = j.gap) (nd : (names (u ++ i::j::w)).Nodup)
    (hit : y.name = i.name ∨ y.name = j.name) :
    initial m z (u ++ i::j::w) = initial (fuse m x y) z (u ++ c::w) ∧
    (gaps m z (u ++ i::j::w)).Perm
      (both (exit m i) (entry m j) i.gap ++ gaps (fuse m x y) z (u ++ c::w)) := by
  have nd' : (names u ++ [i.name,j.name] ++ names w).Nodup := by
    simpa [names] using nd
  have mem : y.name ∈ [i.name,j.name] := by simpa using hit
  obtain ⟨head,_,tail⟩ := List.nodup_append.mp nd'
  have nu : y.name ∉ names u :=
    fun h => (List.nodup_append.mp head).2.2 _ h _ mem rfl
  have nw : y.name ∉ names w :=
    fun h => tail y.name (List.mem_append_right _ mem) y.name h rfl
  obtain ⟨fi,fg⟩ := stable m x y nu (entry m i)
  obtain ⟨li,lg⟩ := stable m x y nw z
  rw [initial_cat,initial_cat (fuse m x y),gaps_append,gaps_append (fuse m x y)]
  have init (n : Place) (d : Cell) (r : Row) : initial n z (d::r) = entry n d := rfl
  simp only [gaps,init,e,f,l,fi,fg,li,lg]
  exact ⟨trivial,slide ..⟩

theorem unjoin (x y : Cell) (z : Point)
    (v : Valid (u ++ x::y::w,p ++ edge x y d h k ++ q)) :
    let m' := fuse m x y
    let s' := fold y u w p q d k
    initial m z (u ++ x::y::w) = initial m' z s'.1 ∧
    initial m z (p ++ edge x y d h k ++ q) = initial m' z s'.2 ∧
    (gaps m z (u ++ x::y::w)).Perm
      (both (exit m x) (entry m y) x.gap ++ gaps m' z s'.1) ∧
    (gaps m z (p ++ edge x y d h k ++ q)).Perm
      (both (exit m x) (entry m y) h ++ gaps m' z s'.2) := by
  have left := cut x y z (u := u) (w := w) (i := x) (j := y) (c := ⟨y.name,false,y.gap⟩)
    m (by simp [entry,fuse]) (by simp [exit,fuse]) rfl v.1 (.inr rfl)
  refine ⟨left.1,?_,left.2,?_⟩
  all_goals
    have nd := v.2.nodup v.1
    cases d
    · have right := cut x y z (u := p) (w := q) (i := ⟨x.name,x.sign,h⟩)
        (j := ⟨y.name,y.sign,k⟩) (c := ⟨y.name,false,k⟩) m
        (by simp [entry,fuse]) (by simp [exit,fuse]) rfl
        (by simpa [edge,Shuffle.chain] using nd) (.inr rfl)
      first | simpa [edge,Shuffle.chain,fold,entry,exit] using right.1
            | simpa [edge,Shuffle.chain,fold,entry,exit] using right.2
    · have right := cut x y z (u := p) (w := q) (i := ⟨y.name,!y.sign,Signed.bar h⟩)
        (j := ⟨x.name,!x.sign,k⟩) (c := ⟨y.name,true,k⟩) m
        (by simp [entry,fuse,exit]) (by simp [exit,fuse,entry]) rfl
        (by simpa [edge,Shuffle.chain] using nd) (.inl rfl)
      first | simpa [edge,Shuffle.chain,fold,entry,exit] using right.1
            | apply List.Perm.trans _ ((both_reverse (exit m x) (entry m y) h).append_right _)
              simpa [edge,Shuffle.chain,fold,entry,exit] using right.2

def extend (F : Frame) (a b : Point) (g h : Signed.Row) : Frame :=
  ⟨F.root,both a b g ++ F.top,both a b h ++ F.bottom⟩

theorem regular (reg : Regular (extend F a b g h)) : Regular F :=
  ⟨(List.nodup_append.mp (show ((both a b g).map Prod.fst ++ F.top.map Prod.fst).Nodup by
      simpa [extend] using reg.top)).2.1,
    (List.nodup_append.mp (show ((both a b h).map Prod.fst ++ F.bottom.map Prod.fst).Nodup by
      simpa [extend] using reg.bottom)).2.1,
    (show (a :: b :: F.top.map Prod.fst).Perm (a :: b :: F.bottom.map Prod.fst) from
      reg.shared).cons_inv.cons_inv⟩

theorem removed (dis : Displays (extend F a b g h) m
    (u ++ x::y::w,p ++ edge x y d (if exit m x = a then h else Signed.bar h) k ++ q))
    (reg : Regular (extend F a b g h))
    (v : Valid (u ++ x::y::w,p ++ edge x y d (if exit m x = a then h else Signed.bar h) k ++ q))
    (dir : (exit m x = a ∧ entry m y = b ∧ x.gap = g) ∨
       (exit m x = b ∧ entry m y = a ∧ x.gap = Signed.bar g)) :
    let s' := fold y u w p q d k
    Displays F (fuse m x y) s' ∧
      initial (fuse m x y) F.root s'.1 = initial m F.root (u ++ x::y::w) := by
  obtain ⟨m1,m2,e1,e2⟩ := unjoin (m := m) x y F.root v
  have ne : b ≠ a :=
    (List.nodup_cons.mp (show (a::b::F.top.map Prod.fst).Nodup from reg.top)).1 ∘
      (fun e => List.mem_cons.mpr (.inl e.symm))
  have top : (both a b g).Perm (both (exit m x) (entry m y) x.gap) := by
    rcases dir with ⟨e,f,j⟩ | ⟨e,f,j⟩ <;> rw [e,f,j]
    exact (both_reverse ..).symm
  have bot : (both a b h).Perm (both (exit m x) (entry m y)
      (if exit m x = a then h else Signed.bar h)) := by
    rcases dir with ⟨e,f,_⟩ | ⟨e,f,_⟩ <;> rw [e,f]
    · rw [ite_eq_left rfl]
    · rw [ite_eq_right ne]
      exact (both_reverse ..).symm
  have up := (top.append_right _).trans (e1.symm.trans dis.top)
  have dn := (bot.append_right _).trans (e2.symm.trans dis.bottom)
  exact ⟨⟨m1.symm.trans (dis.meet.trans m2),up.cons_inv.cons_inv,dn.cons_inv.cons_inv⟩,m1.symm⟩

end Qwe.Rauzy.Chains.Merge
