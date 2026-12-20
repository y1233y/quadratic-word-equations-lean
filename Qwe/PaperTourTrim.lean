import Qwe.PaperTourQuotient

/-! Filtering visits really contracts precisely the omitted names.
This identifies the diagram in the principal-submatrix calculation
with the quotient obtained on the original points. -/
namespace Qwe.Rauzy.PaperChord.Tour
open Diagram

variable {m : Place} {F : Frame} {x y : Point} {l : Tour} {P : Point → Prop}
  {w : Row} {k : Nat → Bool} {E D : List Pair}

private theorem paired_append (p : (E.map Prod.fst).Nodup → Paired E)
    (q : (D.map Prod.fst).Nodup → Paired D)
    (nd : ((E ++ D).map Prod.fst).Nodup) : Paired (E ++ D) := by
  rw [List.map_append] at nd
  intro x y h
  rcases List.mem_append.mp h with a|a
  · have t := p (List.nodup_append.mp nd).1 a
    exact ⟨t.1,List.mem_append_left _ t.2⟩
  · have t := q (List.nodup_append.mp nd).2.1 a
    exact ⟨t.1,List.mem_append_right _ t.2⟩

private theorem paired_pair (x y : Point) (nd : ((mates x y).map Prod.fst).Nodup) :
    Paired (mates x y) := by
  have ne : x ≠ y := by simpa [mates] using nd
  intro a b h
  simp only [mates,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp [mates,ne,ne.symm]

private theorem paired_row (x y : Point) (w : Row)
    (nd : ((endpoints (joinPins m x y w)).map Prod.fst).Nodup) :
    Paired (endpoints (joinPins m x y w)) := by
  induction w generalizing x with
  | nil => exact paired_pair x y nd
  | cons a w ih =>
    rw [joinPins,endpoints,List.map_append] at nd ⊢
    exact paired_append (paired_pair _ _) (ih _) nd

private theorem paired_tour (m : Place) (x : Point) (l : Tour) :
    (((endpoints (tops m x l)).map Prod.fst).Nodup → Paired (endpoints (tops m x l))) ∧
    (((endpoints (bottoms m l)).map Prod.fst).Nodup → Paired (endpoints (bottoms m l))) := by
  induction l generalizing x with
  | nil => constructor <;> intro _ _ _ h <;> cases h
  | cons a l ih =>
    rw [tops,bottoms]
    have ap (r s : List Arc) : endpoints (r ++ s) = endpoints r ++ endpoints s := List.map_append
    rw [ap,ap]
    exact ⟨paired_append (paired_row _ _ _) (ih a.stop).1,
      paired_append (paired_row _ _ _) (ih a.stop).2⟩

theorem Closed.root_mem (c : Closed m x l) : x ∈ marks l := by
  have last (x : Point) (l : Tour) (ne : l ≠ []) : finish x l ∈ marks l := by
    induction l generalizing x with
    | nil => contradiction
    | cons g l ih =>
      cases l with
      | nil => simp [finish,marks]
      | cons => exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (ih g.stop (by simp)))
  simpa only [c.cycle] using last x l c.nonempty

theorem Closed.matchings (c : Closed m x l) : Matchings (diagram m x l) := by
  have eq (r : List Arc) : (endpoints r).map Prod.fst = r.map Prod.fst := by
    simp [endpoints,Function.comp_def]
  have t := c.regular
  have un : ((endpoints (tops m x l)).map Prod.fst).Nodup := by rw [eq]; exact t.top
  have dn : ((endpoints (bottoms m l)).map Prod.fst).Nodup := by rw [eq]; exact t.bottom
  exact ⟨c.points.mem_iff.mpr (List.mem_append_left _ c.root_mem),
    ⟨List.Perm.of_eq (eq _),un,(paired_tour m x l).1 un⟩,
    ⟨(List.Perm.of_eq (eq _)).trans t.shared.symm,dn,(paired_tour m x l).2 dn⟩⟩

private theorem constant_append : ConstantOn (E ++ D) P ↔ ConstantOn E P ∧ ConstantOn D P := by
  exact ⟨fun h => ⟨fun _ _ e => h (List.mem_append_left _ e),
    fun _ _ e => h (List.mem_append_right _ e)⟩,
    fun h _ _ e => (List.mem_append.mp e).elim (fun a => h.1 a) (fun a => h.2 a)⟩

private theorem constant_pair : ConstantOn (mates x y) P ↔ (P x ↔ P y) := by
  refine ⟨fun h => h List.mem_cons_self,fun h a b e => ?_⟩
  simp only [mates,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at e
  rcases e with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact h
  · exact h.symm

private theorem all_pair {c : Cell} :
    (P (m c.name false) ↔ P (m c.name true)) → (P (entry m c) ↔ P (exit m c)) := by
  intro h
  cases e : c.sign <;> simp only [entry,exit,e,Bool.not_true,Bool.not_false]
  · exact h
  · exact h.symm

private theorem row_step {c : Cell} :
    ConstantOn (endpoints (joinPins m x y (c::w))) P ↔
      (P x ↔ P (entry m c)) ∧ ConstantOn (endpoints (joinPins m (exit m c) y w)) P := by
  rw [joinPins,endpoints,List.map_append,constant_append]
  exact and_congr constant_pair Iff.rfl

private theorem from_start {a : Point} (eq : P x ↔ P a)
    (h : ConstantOn (endpoints (joinPins m a y w)) P) :
    ConstantOn (endpoints (joinPins m x y w)) P := by
  cases w with
  | nil => exact constant_pair.mpr (eq.trans (constant_pair.mp h))
  | cons c w =>
    obtain ⟨t,q⟩ := row_step.mp h
    exact row_step.mpr ⟨eq.trans t,q⟩

private theorem row_trace (e : ConstantOn (endpoints (joinPins m x y w)) P)
    (a : ∀ i ∈ names w, k i = false → (P (m i false) ↔ P (m i true))) :
    ConstantOn (endpoints (joinPins m x y (w.filter (survive k)))) P := by
  induction w generalizing x with
  | nil => exact e
  | cons c w ih =>
    obtain ⟨t,q⟩ := row_step.mp e
    have h := ih q (fun i z => a i (List.mem_cons_of_mem _ z))
    cases u : k c.name with
    | false =>
      rw [List.filter_cons_of_neg (by simp [survive,u])]
      exact from_start (t.trans (all_pair (a _ List.mem_cons_self u))) h
    | true =>
      rw [List.filter_cons_of_pos (by exact u)]
      exact row_step.mpr ⟨t,h⟩

private theorem row_anchor (e : ConstantOn (endpoints (joinPins m x y w)) P)
    (x0 : P x) (a : ∀ i ∈ names w, P (m i false) ↔ P (m i true)) :
    ∀ i ∈ names w, ∀ j, P (m i j) := by
  induction w generalizing x with
  | nil => simp [names]
  | cons c w ih =>
    obtain ⟨t,q⟩ := row_step.mp e
    have head := a c.name List.mem_cons_self
    have left := t.mp x0
    have right := (all_pair head).mp left
    intro i z j
    rcases List.mem_cons.mp z with rfl|u
    · cases r : c.sign <;> cases j <;> simp [entry,exit,r] at left right <;> assumption
    · exact ih q right (fun i h => a i (List.mem_cons_of_mem _ h)) _ u j


def arm (b : Bool) (l : Tour) := if b then down l else up l

private theorem arm_cons (b : Bool) (g : Leg) (l : Tour) :
    arm b (g::l) = names (if b then g.lower else g.upper) ++ arm b l := by
  cases b <;> rfl

private theorem arm_row (b : Bool) (x : Point) (g : Leg) (l : Tour) (m : Place) :
    endpoints ((diagram m x (g::l)).row b) =
    endpoints (joinPins m (if b then g.mid else x) (if b then g.stop else g.mid)
      (if b then g.lower else g.upper)) ++ endpoints ((diagram m g.stop l).row b) := by
  cases b <;> exact List.map_append

private theorem arm_trace (b : Bool)
    (e : ConstantOn (endpoints ((diagram m x l).row b)) P)
    (a : ∀ i ∈ arm b l, k i = false → (P (m i false) ↔ P (m i true))) :
    ConstantOn (endpoints ((diagram m x (trim k l)).row b)) P := by
  induction l generalizing x with
  | nil => exact e
  | cons g l ih =>
    rw [arm_cons] at a
    rw [arm_row,constant_append] at e
    rw [trim,List.map_cons,arm_row,constant_append]
    refine ⟨?_,ih e.2 (fun i z => a i (List.mem_append_right _ z))⟩
    have h := row_trace (k := k) e.1 (fun i z => a i (List.mem_append_left _ z))
    cases b <;> exact h

private theorem arm_anchor (b : Bool) (x0 : P x) (marks_ok : ∀ z ∈ marks l, P z)
    (e : ConstantOn (endpoints ((diagram m x l).row b)) P)
    (a : ∀ i ∈ arm b l, P (m i false) ↔ P (m i true)) :
    ∀ i ∈ arm b l, ∀ j, P (m i j) := by
  induction l generalizing x with
  | nil => intro _ h; cases b <;> cases h
  | cons g l ih =>
    rw [arm_cons] at a ⊢
    rw [arm_row,constant_append] at e
    have hx : P (if b then g.mid else x) := by
      split
      · exact marks_ok _ List.mem_cons_self
      · exact x0
    intro i z
    rcases List.mem_append.mp z with z|z
    · exact row_anchor e.1 hx (fun i q => a i (List.mem_append_left _ q)) i z
    · exact ih (marks_ok g.stop (by simp [marks]))
        (fun j t => marks_ok _ (by simp [marks,t])) e.2
        (fun i t => a i (List.mem_append_right _ t)) i z

private theorem marks_trim (k : Nat → Bool) (l : Tour) : marks (trim k l) = marks l ∧
    up (trim k l) = (up l).filter k := by
  induction l with
  | nil => simp [marks,up,trim]
  | cons a l ih =>
    obtain ⟨h,g⟩ := ih
    simp [trim,up,marks,names,List.filter_map,Function.comp_def] at h g ⊢
    exact ⟨h,congrArg (fun t => _ ++ t) g⟩

private theorem partition (k : Nat → Bool) (ns : List Nat) :
    ns.Perm (ns.filter (fun i => !(k i)) ++ ns.filter k) := by
  induction ns with
  | nil => exact .rfl
  | cons i ns ih =>
    cases e : k i
    · simpa [e] using ih.cons i
    · simp only [List.filter_cons,e,Bool.not_true,Bool.false_eq_true,↓reduceIte]
      exact (ih.cons _).trans List.perm_middle.symm

theorem trim_points (c : Closed m x l) (k : Nat → Bool) :
    (diagram m x (trim k l)).points.Perm (marks l ++ pins m ((up l).filter k)) := by
  have p := (c.trimmed k).points
  rw [(marks_trim k l).1,(marks_trim k l).2] at p
  exact p

private theorem trim_side (c : Closed m F.root l) (p : Presents F m l) (k : Nat → Bool)
    (b : Bool) :
    Anchored m ((up l).filter (fun i => !(k i))) (diagram m F.root (trim k l)).points
      (endpoints (F.row b)) ∧
    Traces m ((up l).filter (fun i => !(k i))) (endpoints (F.row b))
      (endpoints ((diagram m F.root (trim k l)).row b)) := by
  have pm : (endpoints (F.row b)).Perm (endpoints ((diagram m F.root l).row b)) := by
    cases b
    · exact p.top
    · exact p.bottom
  have eq : (arm b l).Perm (up l) := by
    cases b
    · exact .rfl
    · exact c.matching.symm
  have along {P : Point → Prop} (e : ConstantOn (endpoints (F.row b)) P) :
      ConstantOn (endpoints ((diagram m F.root l).row b)) P :=
    fun _ _ t => e (pm.mem_iff.mpr t)
  have across {P : Point → Prop} (a : Across m ((up l).filter (fun i => !(k i))) P)
      (i) (z : i ∈ arm b l) (d : k i = false) : P (m i false) ↔ P (m i true) :=
    a i (List.mem_filter.mpr ⟨eq.mem_iff.mp z,by simp [d]⟩)
  refine ⟨?_,fun P e a => arm_trace b (along e) (across a)⟩
  intro P e a all z h
  have mark (y) (hy : y ∈ marks l) :=
    all y ((trim_points c k).mem_iff.mpr (List.mem_append_left _ hy))
  have ac (i) (z : i ∈ arm b l) : P (m i false) ↔ P (m i true) := by
    cases u : k i with
    | false => exact across a i z u
    | true =>
      have go (d : Bool) := all (m i d) ((trim_points c k).mem_iff.mpr
        (List.mem_append_right _ (pin_mem.mpr ⟨i,List.mem_filter.mpr ⟨eq.mem_iff.mp z,u⟩,d,rfl⟩)))
      exact iff_of_true (go _) (go _)
  have src : z ∈ F.points := by
    have q := (pm.map Prod.fst).mem_iff.mp h
    simp only [endpoints,List.map_map,Function.comp_def] at q
    exact (presents_points p c).mem_iff.mpr
      ((c.regular.row_support b).trans c.points |>.mem_iff.mp q)
  rcases List.mem_append.mp ((presents_points p c).mem_iff.mp src) with v|v
  · exact mark _ v
  obtain ⟨i,hi,d,rfl⟩ := pin_mem.mp v
  exact arm_anchor b (mark _ c.root_mem) mark (along e) ac i (eq.mem_iff.mpr hi) d

theorem trim_quotient (c : Closed m F.root l) (p : Presents F m l) (k : Nat → Bool) :
    Quotient m F ((up l).filter (fun i => !(k i))) (diagram m F.root (trim k l)) := by
  obtain ⟨a,b⟩ := trim_side c p k false
  obtain ⟨u,v⟩ := trim_side c p k true
  refine ⟨rfl,?_,a,u,b,v⟩
  have ord : (pins m (up l)).Perm
      (pins m ((up l).filter (fun i => !(k i))) ++ pins m ((up l).filter k)) := by
    simpa [pins] using (partition k (up l)).flatMap_right (fun i => [m i false,m i true])
  have sw := (List.perm_append_comm (l₁ := marks l)
    (l₂ := pins m ((up l).filter (fun i => !(k i))))).append_right (pins m ((up l).filter k))
  rw [List.append_assoc,List.append_assoc] at sw
  exact (presents_points p c).trans ((ord.append_left _).trans
    (sw.trans ((trim_points c k).symm.append_left _)))

end Qwe.Rauzy.PaperChord.Tour
