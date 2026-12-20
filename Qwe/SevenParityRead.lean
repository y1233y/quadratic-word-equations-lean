import Qwe.FinitePrefix
import Qwe.Parity

/-! Traversing an edge of a displayed matching determines both the
other endpoint and the stable tag, in either direction. -/
namespace Qwe.Rauzy.Seven
open Diagram Parity

def readAt (E : List Arc) (l : Tag) (x : Point) := l (Diagram.label E x)

structure Edge (E : List Arc) (l : Tag) (x y : Point) (a : Nat) : Prop where
  next : partner (endpoints E) x = y
  back : partner (endpoints E) y = x
  left : a = readAt E l x
  right : a = readAt E l y

variable {E : List Arc} {F : Frame} {m : Place} {l r : Tag} {x y u v : Point}
  {a b : Nat} {s : State} {p : Local.Row}

theorem Edge.rev (e : Edge E l x y a) : Edge E l y x a :=
  ⟨e.back,e.next,e.right,e.left⟩

theorem Edge.align (e : Edge E l x y a) (f : Edge E l u v b) (same : x = u) :
    y = v ∧ a = b := by
  subst u
  exact ⟨e.next.symm.trans f.next,e.left.trans f.left.symm⟩

def chain (E : List Arc) (l : Tag) (m : Place) (z : Point) : Row → Prop
  | [] => True
  | c::w => Edge E l (exit m c) (initial m z w) (readAt E l (exit m c)) ∧ chain E l m z w

def readings (E : List Arc) (l : Tag) (m : Place) (w : Row) :=
  w.map (fun c => readAt E l (exit m c))

private theorem row_tags {z : Point} {w : Row} {points : List Point} (stable : Parity.Stable l)
    (nd : (E.map Prod.fst).Nodup) (perfect : Perfect points (endpoints E))
    (sub : gaps m z w ⊆ E) :
    chain E l m z (w.map blankCell) ∧ tags l w = readings E l m (w.map blankCell) := by
  induction w with
  | nil => exact ⟨trivial,rfl⟩
  | cons c w ih =>
    obtain ⟨rest,restTags⟩ := ih (fun _ h => sub (List.mem_append_right _ h))
    have edge : (exit m c,initial m z w,c.gap) ∈ E := sub List.mem_cons_self
    have back : (initial m z w,exit m c,Signed.bar c.gap) ∈ E :=
      sub (List.mem_cons_of_mem _ List.mem_cons_self)
    have first : readAt E l (exit m c) = l c.gap := congrArg l (get_label nd edge)
    have final : readAt E l (initial m z w) = l c.gap :=
      (congrArg l (get_label nd back)).trans (stable _)
    have eq : initial m z (w.map blankCell) = initial m z w := by cases w <;> rfl
    rw [List.map_cons,chain,eq]
    refine ⟨⟨⟨?_,?_,rfl,first.trans final.symm⟩,rest⟩,?_⟩
    · exact perfect.get (List.mem_map_of_mem (f := fun t : Arc => (t.1,t.2.1)) edge)
    · exact perfect.get (List.mem_map_of_mem (f := fun t : Arc => (t.1,t.2.1)) back)
    · change l c.gap :: tags l w = readAt E l (exit m c) :: readings E l m (w.map blankCell)
      rw [first,restTags]

def base (s : State) := inv (names s.1) + inv (names s.2) + signs s.1 + signs s.2

structure Seen (F : Frame) (m : Place) (l r : Tag) (s : State) (p : Local.Row) : Prop where
  meet : initial m F.root (Finite.state p).1 = initial m F.root (Finite.state p).2
  top : chain F.top l m F.root (Finite.state p).1
  bot : chain F.bottom r m F.root (Finite.state p).2
  upper : tags l s.1 = readings F.top l m (Finite.state p).1
  lower : tags r s.2 = readings F.bottom r m (Finite.state p).2
  parity : I l r s = (base (Finite.state p) + inv (tags l s.1) + inv (tags r s.2)) % 2

private theorem blank_base (s : State) : base (blank s) = base s := by
  simp [base,names,signs,blank,List.map_map,List.countP_map,blankCell,Function.comp_def]

theorem normalize (reg : Regular F) (d : Displays F m s) (v : Proper s)
    (hl : Parity.Stable l) (hr : Parity.Stable r) (h : Bare (Finite.state p) s) :
    ∃ n, Seen F n l r s p := by
  obtain ⟨f,b,hf,sf,eq⟩ := Equivalent.symm h
  let t := rename f b s
  have e : Equivalent s t := ⟨f,b,hf,sf,rfl⟩
  have blank_eq : blank t = Finite.state p := by
    rw [Finite.blank_state] at eq
    exact (show blank t = rename f b (blank s) by
      simp [t,blank,rename,List.map_map,Function.comp_def,blankCell,paint]).trans eq
  obtain ⟨n,d'⟩ := d.equivalent e
  have top : tags l t.1 = tags l s.1 := by
    simp [t,tags,rename,List.map_map,Function.comp_def,paint]
  have bot : tags r t.2 = tags r s.2 := by
    simp [t,tags,rename,List.map_map,Function.comp_def,paint]
  have start (u : Row) : initial n F.root (u.map blankCell) = initial n F.root u := by
    cases u <;> rfl
  obtain ⟨ct,ut⟩ := row_tags hl reg.top (d'.gap_perfect reg false) d'.top.subset
  obtain ⟨cb,ub⟩ := row_tags hr reg.bottom (d'.gap_perfect reg true) d'.bottom.subset
  refine ⟨n,?_,?_,?_,?_,?_,?_⟩ <;> rw [←blank_eq]
  · exact (start _).trans (d'.meet.trans (start _).symm)
  · exact ct
  · exact cb
  · exact top.symm.trans ut
  · exact bot.symm.trans ub
  rw [e.parity v.1,I_eq l r (e.valid v.1),blank_base,direct,weight,weight,top,bot,base]
  omega

end Qwe.Rauzy.Seven
