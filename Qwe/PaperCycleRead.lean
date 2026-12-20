import Qwe.PaperCycleEdges
import Qwe.InvColorPins
import Qwe.FilterProject
import Qwe.CycleRigidPins

/-! Lifting connectivity through a deletion. A gap of either
restricted row is a path of the original colour alternating with
removed pairs. Every original point lies on one of these paths. -/
namespace Qwe.Rauzy.Seven.Deletion
open Diagram Marked
variable {F G : Frame} {m n : Place} {s t : State} {k : Nat → Bool}
  {A : Nat → Prop} {f : Point → Point} {u w : Row}

private theorem path_row (fix : f G.root = F.root)
    (real : ∀ i ∈ names w, ∀ b, f (n i b) = m i b)
    (pts : ∀ i ∈ names w, ∀ b, n i b ∈ G.points)
    (root : G.root ∈ G.points)
    (off : ∀ i ∈ names u, k i = false → A i)
    (row : (u.filter (fun x => k x.name)).map blankCell = w.map blankCell)
    (arc : ∀ ⦃x y g⦄, (x,y,g) ∈ gaps m F.root u → Connected F x y) :
    Joined F m A (initial m F.root u) (f (initial n G.root w)) ∧
    initial n G.root w ∈ G.points ∧
    (∀ ⦃x y g⦄, (x,y,g) ∈ gaps n G.root w → Joined F m A (f x) (f y)) ∧
    ∀ i ∈ names u, ∀ b, ∃ z ∈ G.points, Joined F m A (m i b) (f z) := by
  induction u generalizing w with
  | nil =>
    have h : w = [] := by simpa using row.symm
    subst w
    exact ⟨by rw [initial,initial,fix]; exact .refl _,root,by simp [gaps],by simp [names]⟩
  | cons x u ih =>
    have old : Joined F m A (exit m x) (initial m F.root u) :=
      .cycle (arc (g := x.gap) List.mem_cons_self)
    have sub : ∀ i ∈ names u, k i = false → A i :=
      fun _ a => off _ (List.mem_cons_of_mem _ a)
    have tail : ∀ ⦃p q g⦄, (p,q,g) ∈ gaps m F.root u → Connected F p q :=
      fun _ _ _ a => arc (List.mem_append_right _ a)
    cases b : k x.name with
    | false =>
      rw [List.filter_cons_of_neg (by exact Bool.eq_false_iff.mp b)] at row
      obtain ⟨first,mem,paths,all⟩ := ih real pts sub row tail
      have lost : Joined F m A (m x.name false) (m x.name true) :=
        .pair (off _ List.mem_cons_self b)
      have both (d) : Joined F m A (m x.name d) (f (initial n G.root w)) := by
        have a : Joined F m A (m x.name d) (exit m x) := by
          unfold exit
          cases d <;> cases x.sign <;> first | exact lost | exact lost.symm | exact .refl _
        exact a.trans (old.trans first)
      refine ⟨both _,mem,paths,?_⟩
      intro i h d
      rcases List.mem_cons.mp h with rfl|a
      · exact ⟨_,mem,both _⟩
      exact all i a d
    | true =>
      rw [List.filter_cons_of_pos (by exact b),List.map_cons] at row
      cases w with
      | nil => contradiction
      | cons y w =>
        obtain ⟨id,rest⟩ := List.cons.inj row
        have eq : x.name = y.name := by have h := congrArg Cell.name id; exact h
        have sign : x.sign = y.sign := by have h := congrArg Cell.sign id; exact h
        obtain ⟨first,_,paths,all⟩ := ih
          (fun _ a => real _ (List.mem_cons_of_mem _ a))
          (fun _ a => pts _ (List.mem_cons_of_mem _ a)) sub rest tail
        have hit (b) := real y.name List.mem_cons_self b
        have atExit : f (exit n y) = exit m x := by rw [exit,exit,eq,sign,hit]
        refine ⟨?_,pts _ List.mem_cons_self _,?_,?_⟩
        · rw [initial,initial,entry,entry,eq,sign,hit]
          exact .refl _
        · have a : Joined F m A (f (exit n y)) (f (initial n G.root w)) :=
            atExit.symm ▸ old.trans first
          intro i j g h
          rcases List.mem_cons.mp h with h|h
          · cases h; exact a
          rcases List.mem_cons.mp h with h|h
          · cases h; exact a.symm
          exact paths h
        intro i h d
        rcases List.mem_cons.mp h with rfl|h
        · rw [eq]
          exact ⟨_,pts _ List.mem_cons_self d,by rw [hit]; exact .refl _⟩
        exact all _ h _

private theorem entry_kept (m : Place) (z : Point) (a : Plus.Ready k u)
    (row : (u.filter (fun x => k x.name)).map blankCell = w.map blankCell) :
    initial m z w = initial m z u := by
  obtain ⟨x,r,rfl,h⟩ := a
  rw [Rigid.same_initial m z row.symm,List.filter_cons_of_pos (by exact h)]
  rfl

theorem names_kept (eq : blank (restrictTo k s) = blank t) :
    names t.1 = (names s.1).filter k := by
  have h := congrArg (fun z : State => names z.1) eq.symm
  simpa only [blank,names,restrictTo,blankCell,List.map_map,Function.comp_def,List.filter_map] using h

structure Lifts (s t : State) (F G : Frame) (m n : Place) (f : Point → Point) : Prop where
  root : f G.root = F.root
  pins : ∀ i ∈ names t.1, ∀ b, f (n i b) = m i b
  send : ∀ ⦃x y⦄, Connected G x y → Joined F m (Hidden s t) (f x) (f y)
  cover : ∀ x ∈ F.points, ∃ y ∈ G.points, Joined F m (Hidden s t) x (f y)

theorem lift (v : Proper s) (w : Proper t) (ht : Plus.Ready k s.1) (hb : Plus.Ready k s.2)
    (eq : blank (restrictTo k s) = blank t)
    (d : Displays F m s) (e : Displays G n t) (r : Regular G) :
    ∃ f, Lifts s t F G m n f := by
  have top := congrArg Prod.fst eq
  have bot := congrArg Prod.snd eq
  have meet := (entry_kept m F.root ht (w := t.1) top).trans
    (d.meet.trans (entry_kept m F.root hb (w := t.2) bot).symm)
  obtain ⟨f,fix,real⟩ := Reconstruct.link ⟨r,e,w.1,w.2.1⟩ m F.root meet
  have root : G.root ∈ G.points := ((auxiliary_support n G.root
    (show t.1 ≠ [] from Trace.nonempty w.2.1 false)).trans (e.top.map Prod.fst)).mem_iff.mp
      List.mem_cons_self
  have pts := Inversion.pin_points e r w
  have off (i) (hi : i ∈ names s.1) (g : k i = false) : Hidden s t i :=
    ⟨hi,by rw [names_kept eq]; simp [g]⟩
  obtain ⟨_,_,up,all⟩ := path_row (n:=n) (k:=k) (m:=m) (u:=s.1) (w:=t.1)
    fix real pts root off top (fun _ _ _ a => .edge (List.mem_append_left _ (d.top.mem_iff.mp a)))
  obtain ⟨_,_,down,_⟩ := path_row (n:=n) (k:=k) (m:=m) (u:=s.2) (w:=t.2)
    fix (fun i hi => real i (w.1.2.mem_iff.mpr hi)) (fun i hi => pts i (w.1.2.mem_iff.mpr hi))
      root (fun i h => off i (v.1.2.mem_iff.mpr h)) bot
      (fun _ _ _ a => .edge (List.mem_append_right _ (d.bottom.mem_iff.mp a)))
  refine ⟨f,fix,real,?_,?_⟩
  · intro x y path
    induction path with
    | self => exact .refl _
    | edge h =>
      rcases List.mem_append.mp h with h|h
      · exact up (e.top.mem_iff.mpr h)
      · exact down (e.bottom.mem_iff.mpr h)
    | symm _ ih => exact ih.symm
    | trans _ _ a b => exact a.trans b
  intro x hx
  rcases Inversion.point_cases d hx with rfl|⟨i,hi,b,rfl⟩
  · exact ⟨_,root,by rw [fix]; exact .refl _⟩
  exact all i hi b

end Qwe.Rauzy.Seven.Deletion
