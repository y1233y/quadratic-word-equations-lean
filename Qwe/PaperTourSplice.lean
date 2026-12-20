import Qwe.PaperTourCycle

/-! Inverting one contraction. Work on both directions of each edge,
so the sign of a reinserted visit is forced by the direction of the lap.
The order of deletion and the labels on the arcs are unrestricted. -/
namespace Qwe.Rauzy.PaperChord.Tour
open Diagram

/-- A single matching contracts the path a-x-y-b to a-b. -/
def Joins (x y : Point) (old new : List Pair) : Prop :=
  ∃ a b tail, old.Perm (mates x a ++ mates y b ++ tail) ∧
    new.Perm (mates a b ++ tail)

structure Cut (m : Place) (F : Frame) (i : Nat) (G : Frame) : Prop where
  root : G.root = F.root
  top : Joins (m i false) (m i true) (endpoints F.top) (endpoints G.top)
  bottom : Joins (m i false) (m i true) (endpoints F.bottom) (endpoints G.bottom)

inductive Contracts (m : Place) : Frame → List Nat → Frame → Prop
  | done {F G} : G.root = F.root →
      (endpoints F.top).Perm (endpoints G.top) →
      (endpoints F.bottom).Perm (endpoints G.bottom) → Contracts m F [] G
  | step {F G H i js} : Cut m F i G → Contracts m G js H → Contracts m F (i::js) H

variable {m : Place} {x y a b : Point} {i : Nat} {F G H : Frame} {js : List Nat}
  {u v w : List Pair}

theorem Joins.points (h : Joins x y u v) :
    (u.map Prod.fst).Perm (x :: y :: v.map Prod.fst) := by
  obtain ⟨a,b,t,p,q⟩ := h
  exact (p.map Prod.fst).trans ((List.Perm.cons x (.swap y a _)).trans
    (.cons _ (.cons _ (q.symm.map Prod.fst))))

private theorem ep_points (l : List Arc) : (endpoints l).map Prod.fst = l.map Prod.fst := by
  simp [endpoints,Function.comp_def]

theorem Cut.points (h : Cut m F i G) :
    F.points.Perm (m i false :: m i true :: G.points) := by
  simpa only [ep_points,Frame.points] using h.top.points

theorem Cut.regular (h : Cut m F i G) (r : Regular F) : Regular G := by
  have b := h.bottom.points
  simp only [ep_points] at b
  exact ⟨(List.nodup_cons.mp (List.nodup_cons.mp (h.points.nodup r.top)).2).2,
    (List.nodup_cons.mp (List.nodup_cons.mp (b.nodup r.bottom)).2).2,
    (h.points.symm.trans (r.shared.trans b)).cons_inv.cons_inv⟩

theorem Contracts.root (h : Contracts m F js H) : H.root = F.root := by
  induction h with
  | done r _ _ => exact r
  | step a _ ih => exact ih.trans a.root

theorem Contracts.points (h : Contracts m F js H) : F.points.Perm (pins m js ++ H.points) := by
  induction h with
  | done _ a _ => simpa [Frame.points,ep_points,pins] using (a.map Prod.fst)
  | step a _ ih => exact a.points.trans (.cons _ (.cons _ ih))

private def Split (m : Place) (i : Nat) (a b : Point) (u v : List Pair) : Prop :=
  ∀ z, v.count z + (mates a b).count z =
    u.count z + (mates (m i false) a).count z + (mates (m i true) b).count z

private theorem Split.left (s : Split m i a b u v) (w : List Pair) :
    Split m i a b (w ++ u) (w ++ v) := by
  intro z
  rw [List.count_append, List.count_append]
  have := s z
  omega

private theorem Split.right (s : Split m i a b u v) (w : List Pair) :
    Split m i a b (u ++ w) (v ++ w) := by
  intro z
  rw [List.count_append, List.count_append]
  have := s z
  omega

private theorem Split.matches {tail : List Pair}
    (s : Split m i a b u v) (p : w.Perm (mates (m i false) a ++ mates (m i true) b ++ tail))
    (q : u.Perm (mates a b ++ tail)) : w.Perm v := by
  apply List.perm_iff_count.mpr
  intro z
  have hz := s z
  rw [q.count_eq, List.count_append] at hz
  rw [p.count_eq,List.count_append,List.count_append]
  omega

private theorem expand_edge (m : Place) (i : Nat) (mem : (a,b) ∈ mates x y) :
    ∃ t : Cell, t.name = i ∧
      Split m i a b (mates x y) (mates x (entry m t) ++ mates (exit m t) y) := by
  simp only [mates,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at mem
  rcases mem with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · refine ⟨⟨i,false,[]⟩,rfl,fun z => ?_⟩
    simp [mates,entry,exit,List.count_cons]; omega
  · refine ⟨⟨i,true,[]⟩,rfl,fun z => ?_⟩
    simp [mates,entry,exit,List.count_cons]; omega

private theorem expand_row (i : Nat) {l : Row}
    (e : (a,b) ∈ endpoints (joinPins m x y l)) :
    ∃ r : Row, (names r).Perm (i::names l) ∧
      (∀ f : Nat → Bool, f i = false → r.filter (survive f) = l.filter (survive f)) ∧
      Split m i a b (endpoints (joinPins m x y l)) (endpoints (joinPins m x y r)) := by
  induction l generalizing x with
  | nil =>
    obtain ⟨t,ht,s⟩ := expand_edge (a := a) (b := b) (x := x) (y := y) m i e
    exact ⟨[t],by simp [names,ht],fun f hf => by simp [survive,ht,hf],s⟩
  | cons z l ih =>
    rw [joinPins,endpoints,List.map_append] at e
    rcases List.mem_append.mp e with e|e
    · obtain ⟨t,ht,s⟩ := expand_edge (a := a) (b := b) (x := x) (y := entry m z) m i e
      refine ⟨t::z::l,by simp [names,ht],fun f hf =>
        List.filter_cons_of_neg (by simp [survive,ht,hf]),?_⟩
      exact s.right (endpoints (joinPins m (exit m z) y l))
    · obtain ⟨r,p,d,s⟩ := ih e
      refine ⟨z::r,(p.cons _).trans (.swap _ _ _),?_,?_⟩
      · intro f hf; simp only [List.filter_cons,d f hf]
      · exact s.left (mates x (entry m z))


private theorem expand_up (i : Nat) {l : Tour}
    (e : (a,b) ∈ endpoints (tops m x l)) :
    ∃ l' : Tour, (up l').Perm (i::up l) ∧ down l' = down l ∧
      bottoms m l' = bottoms m l ∧
      (∀ f : Nat → Bool, f i = false → trim f l' = trim f l) ∧
      Split m i a b (endpoints (tops m x l)) (endpoints (tops m x l')) := by
  induction l generalizing x with
  | nil => cases e
  | cons z l ih =>
    rw [tops,endpoints,List.map_append] at e
    rcases List.mem_append.mp e with e|e
    · obtain ⟨r,p,d,s⟩ := expand_row (m := m) (x := x) (y := z.mid) i e
      refine ⟨{z with upper := r}::l, p.append_right _,rfl,rfl,?_,?_⟩
      · intro f hf; simp only [trim,List.map_cons,d f hf]
      · simp only [tops,endpoints,List.map_append]
        exact s.right _
    · obtain ⟨r,p,d,c,t,s⟩ := ih e
      refine ⟨z::r,(p.append_left _).trans List.perm_middle, by simp [down,d],
        by simp [bottoms,c],?_,?_⟩
      · intro f hf
        simp only [trim,List.map_cons] at *
        rw [t f hf]
      · simp only [tops,endpoints,List.map_append]
        exact s.left _

private theorem expand_down (x : Point) (i : Nat) {l : Tour}
    (e : (a,b) ∈ endpoints (bottoms m l)) :
    ∃ l' : Tour, (down l').Perm (i::down l) ∧ up l' = up l ∧
      tops m x l' = tops m x l ∧
      (∀ f : Nat → Bool, f i = false → trim f l' = trim f l) ∧
      Split m i a b (endpoints (bottoms m l)) (endpoints (bottoms m l')) := by
  induction l generalizing x with
  | nil => cases e
  | cons z l ih =>
    rw [bottoms,endpoints,List.map_append] at e
    rcases List.mem_append.mp e with e|e
    · obtain ⟨r,p,d,s⟩ := expand_row (m := m) (x := z.mid) (y := z.stop) i e
      refine ⟨{z with lower := r}::l, p.append_right _,rfl,rfl,?_,?_⟩
      · intro f hf; simp only [trim,List.map_cons,d f hf]
      · simp only [bottoms,endpoints,List.map_append]
        exact s.right _
    · obtain ⟨r,p,d,c,t,s⟩ := ih z.stop e
      refine ⟨z::r,(p.append_left _).trans List.perm_middle, by simp [up,d],
        by simp [tops,c],?_,?_⟩
      · intro f hf
        simp only [trim,List.map_cons] at *
        rw [t f hf]
      · simp only [bottoms,endpoints,List.map_append]
        exact s.left _

def bare (l : Tour) := trim (fun _ => false) l

theorem bare_data (l : Tour) (x : Point) :
    marks (bare l) = marks l ∧ finish x (bare l) = finish x l ∧ (bare l).length = l.length ∧
    up (bare l) = [] ∧ down (bare l) = [] := by
  induction l generalizing x with
  | nil => simp [bare,trim,marks,finish,up,down]
  | cons g l ih =>
    obtain ⟨a,b,c,d,e⟩ := ih g.stop
    simp [bare,trim,marks,finish,up,down,survive,names] at a b c d e ⊢
    exact ⟨a,b,by simpa [names] using d,by simpa [names] using e⟩

theorem Cut.expand (cut : Cut m F i G) (rf : Regular F) {l : Tour}
    (h : Closed m G.root l) (p : Presents G m l) :
    ∃ w : Tour, Closed m F.root w ∧ Presents F m w ∧
      (up w).Perm (i::up l) ∧ bare w = bare l := by
  obtain ⟨a,b,u,p₁,q₁⟩ := cut.top
  obtain ⟨c,d,v,p₂,q₂⟩ := cut.bottom
  have top := p.top.symm.trans q₁
  have bot := p.bottom.symm.trans q₂
  obtain ⟨r,ur,dr,br,tr,sr⟩ :=
    expand_up i (top.mem_iff.mpr (List.mem_append_left _ List.mem_cons_self))
  rw [←br] at bot
  obtain ⟨w,dw,uw,tw,sw,bw⟩ :=
    expand_down G.root i (bot.mem_iff.mpr (List.mem_append_left _ List.mem_cons_self))
  have eq : bare w = bare l := (sw _ rfl).trans (tr _ rfl)
  have mask := bare_data w G.root
  rw [eq,(bare_data l G.root).1,(bare_data l G.root).2.1,(bare_data l G.root).2.2.1] at mask
  have ord : (up w).Perm (i::up l) := by rw [uw]; exact ur
  have rest : (marks w ++ pins m (up w)).Nodup := by
    have pr : (pins m (up w)).Perm (m i false :: m i true :: pins m (up l)) :=
      ord.flatMap_right (fun j => [m j false,m j true])
    have base := cut.points.trans ((presents_points p h).cons _ |>.cons _)
    have pm := (pr.append_left (marks w)).trans (List.perm_middle.trans
      (List.Perm.cons _ List.perm_middle))
    rw [←mask.1] at pm ⊢
    exact pm.symm.nodup (base.nodup rf.top)
  refine ⟨w,⟨?_,?_,?_,rest⟩,⟨?_,bw.matches p₂ bot⟩,ord,eq⟩
  · exact List.length_pos_iff.mp (mask.2.2.1 ▸ List.length_pos_iff.mpr h.nonempty)
  · rw [←cut.root,←mask.2.1,h.cycle]
  · rw [dr] at dw
    exact ord.trans ((h.matching.cons _).trans dw.symm)
  · rw [←cut.root,tw]
    exact sr.matches p₁ top


theorem bare_of_empty {l : Tour} (u : up l = []) (d : down l = []) : bare l = l := by
  induction l with
  | nil => rfl
  | cons g l ih =>
    simp only [up,down,List.append_eq_nil_iff] at u d
    have a : g.upper = [] := List.map_eq_nil_iff.mp u.1
    have b : g.lower = [] := List.map_eq_nil_iff.mp d.1
    have e := ih u.2 d.2
    cases g
    simp only [bare,trim] at *
    simp [a,b,e]

/-- Expand every edge of the quotient by undoing the actual pair
deletions. Every pair is recorded once on each side, and erasing
all visits recovers the given contracted frame. -/
theorem Contracts.expand (h : Contracts m F js G) (rf : Regular F)
    (r : Matchings G) (one : (Marked.classes G).length = 1) :
    ∃ l : Tour, Closed m F.root l ∧ Presents F m l ∧
      (up l).Perm js ∧ Presents G m (bare l) ∧ (marks l).Perm G.points := by
  induction h with
  | @done F G root t b =>
    obtain ⟨l,cl,p,u,pm⟩ := compact_tour m r one
    have d := cl.matching.symm.trans (List.Perm.of_eq u)
    have cp : Presents F m l :=
      ⟨by rw [← root]; exact t.trans p.top,b.trans p.bottom⟩
    exact ⟨l,by rw [←root]; exact cl,cp,List.Perm.of_eq u,by
      rw [bare_of_empty u (List.perm_nil.mp d)]; exact p,pm⟩
  | step c _ ih =>
    obtain ⟨l,cl,p,u,b,pm⟩ := ih (c.regular rf) r one
    obtain ⟨w,cw,pw,uw,e⟩ := c.expand rf cl p
    refine ⟨w,cw,pw,uw.trans (u.cons _),by rw [e]; exact b,?_⟩
    rw [←(bare_data w F.root).1,e,(bare_data l F.root).1]
    exact pm

/-- The label-preserving contraction used by the seven-variable
argument realizes the same unlabelled splice. -/
theorem cut_of_fuse {D : Expansion}
    (h : Seven.Fuse.Cut F (m i false) (m i true) i G D) : Cut m F i G := by
  obtain ⟨a,b,c,d,g,h,j,k,u,v,p,q,rfl,_⟩ := h.spec
  have row (s : Bool) (a b : Point) (u : List Arc) :
      endpoints (Seven.Fuse.cutEdges s a b u) = mates a b ++ endpoints u := by
    simp [Seven.Fuse.cutEdges,endpoints,List.map_map,Function.comp_def,Seven.Fuse.arc,both,mates]
  refine ⟨rfl,⟨a,b,endpoints u,?_,List.Perm.of_eq (row false a b u)⟩,
    ⟨c,d,endpoints v,?_,List.Perm.of_eq (row true c d v)⟩⟩
  · simpa [endpoints,List.map_append,both,mates] using
      p.symm.map (fun a : Arc => (a.1,a.2.1))
  · simpa [endpoints,List.map_append,both,mates] using
      q.symm.map (fun a : Arc => (a.1,a.2.1))

end Qwe.Rauzy.PaperChord.Tour
