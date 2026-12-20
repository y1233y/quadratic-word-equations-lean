import Qwe.PaperTourPaths

/-! The abstract quotient exists for every disjoint deletion with no
closed component in either matching. Its edges are independent of
the order of deletions. -/
namespace Qwe.Rauzy.PaperChord.Tour
open Diagram

variable {m : Place} {js ks : List Nat} {F G H : Frame} {x y : Point} {i : Nat}
  {E D T : List Pair} {ps vs : List Point} {P : Point → Prop}

theorem Joins.projects (s : Joins x y E D) (e : ConstantOn E P) (a : P x ↔ P y) :
    ConstantOn D P := by
  obtain ⟨u,v,t,h,g⟩ := s
  have p : P u ↔ P v := (e (h.mem_iff.mpr List.mem_cons_self)).symm.trans
    (a.trans (e (h.mem_iff.mpr (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
  intro z w f
  rcases List.mem_append.mp (g.mem_iff.mp f) with z|z
  · simp only [mates,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at z
    rcases z with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact p
    · exact p.symm
  · exact e (h.mem_iff.mpr (List.mem_append_right _ z))

theorem Joins.fills (s : Joins x y E D) (e : ConstantOn E P) (a : P x ↔ P y)
    (all : ∀ z ∈ D.map Prod.fst, P z) : ∀ z ∈ E.map Prod.fst, P z := by
  have pm := s.points
  obtain ⟨u,v,t,h,g⟩ := s
  have xok : P x := (e (h.mem_iff.mpr List.mem_cons_self)).mpr
    (all u ((g.map Prod.fst).mem_iff.mpr List.mem_cons_self))
  intro z mz
  rcases List.mem_cons.mp (pm.mem_iff.mp mz) with rfl|f
  · exact xok
  rcases List.mem_cons.mp f with rfl|f
  · exact a.mp xok
  · exact all _ f

theorem Anchored.add (s : Joins (m i false) (m i true) E D)
    (a : Anchored m js ps D) : Anchored m (i::js) ps E := by
  intro P e b all
  have eq := b _ List.mem_cons_self
  exact s.fills e eq (a _ (s.projects e eq) (fun j m => b j (List.mem_cons_of_mem _ m)) all)

theorem Traces.add (s : Joins (m i false) (m i true) E D)
    (a : Traces m js D T) : Traces m (i::js) E T := by
  intro P e b
  exact a P (s.projects e (b _ List.mem_cons_self)) (fun j m => b j (List.mem_cons_of_mem _ m))

theorem Contracts.quotient (c : Contracts m F js G) (g : Matchings G) : Quotient m F js G := by
  suffices a : Anchored m js G.points (endpoints F.top) ∧
      Anchored m js G.points (endpoints F.bottom) ∧
      Traces m js (endpoints F.top) (endpoints G.top) ∧
      Traces m js (endpoints F.bottom) (endpoints G.bottom) from
    ⟨c.root,c.points,a.1,a.2.1,a.2.2.1,a.2.2.2⟩
  induction c with
  | done _ t b =>
    exact ⟨fun _ _ _ h _ a => h _ (((t.map Prod.fst).trans g.top.support).mem_iff.mp a),
      fun _ _ _ h _ a => h _ (((b.map Prod.fst).trans g.bottom.support).mem_iff.mp a),
      fun _ u _ _ _ a => u (t.mem_iff.mpr a),fun _ u _ _ _ a => u (b.mem_iff.mpr a)⟩
  | step c _ ih =>
    obtain ⟨t,b,u,d⟩ := ih g
    exact ⟨t.add c.top,b.add c.bottom,u.add c.top,d.add c.bottom⟩

theorem exists_quotient (h : Matchings F) (s : F.points.Perm (pins m js ++ ps))
    (root : F.root ∈ ps) (a : Anchored m js ps (endpoints F.top))
    (b : Anchored m js ps (endpoints F.bottom)) :
    ∃ G, Matchings G ∧ G.points.Perm ps ∧ Contracts m F js G ∧ Quotient m F js G := by
  induction js generalizing F with
  | nil =>
    have c : Contracts m F [] F := .done rfl .rfl .rfl
    exact ⟨F,h,s,c,c.quotient h⟩
  | cons i js ih =>
    obtain ⟨H,c,h',t⟩ := contract_one h s root a b
    obtain ⟨G,g,p,d,_⟩ := ih h' t (by rw [c.root]; exact root)
      (a.drop c.top h.top s) (b.drop c.bottom h.bottom s)
    have q := Contracts.step c d
    exact ⟨G,g,p,q,q.quotient g⟩

theorem Quotient.reorder (q : Quotient m F js G) (p : js.Perm ks) : Quotient m F ks G := by
  have w : (pins m js).Perm (pins m ks) := p.flatMap_right _
  have keep (P) (a : Across m ks P) : Across m js P := fun i h => a i (p.mem_iff.mp h)
  exact ⟨q.root,q.points.trans (w.append_right _),fun P e a => q.up P e (keep P a),
    fun P e a => q.down P e (keep P a),fun P e a => q.top P e (keep P a),
    fun P e a => q.bottom P e (keep P a)⟩

theorem Quotient.unique (q : Quotient m F js G) (r : Quotient m F js H)
    (h : Matchings F) (g : Matchings G) (k : Matchings H) :
    G.root = H.root ∧ (endpoints G.top).Perm (endpoints H.top) ∧
      (endpoints G.bottom).Perm (endpoints H.bottom) := by
  induction js generalizing F with
  | nil =>
    have p : F.points.Perm G.points := q.points
    have v : F.points.Perm H.points := r.points
    exact ⟨q.root.trans r.root.symm,
      (base_perm h.top g.top p q.top).symm.trans (base_perm h.top k.top v r.top),
      (base_perm h.bottom g.bottom p q.bottom).symm.trans (base_perm h.bottom k.bottom v r.bottom)⟩
  | cons i js ih =>
    obtain ⟨U,c,w,_⟩ := contract_one h q.points (q.root ▸ g.root) q.up q.down
    have rest {V : Frame} (v : Matchings V) (z : Quotient m F (i::js) V) :
        Quotient m U js V := by
      have pm : U.points.Perm (pins m js ++ V.points) :=
        (c.points.symm.trans z.points).cons_inv.cons_inv
      exact ⟨z.root.trans c.root.symm,pm,z.up.drop c.top h.top z.points,
        z.down.drop c.bottom h.bottom z.points,z.top.drop c.top h.top z.points v.top,
        z.bottom.drop c.bottom h.bottom z.points v.bottom⟩
    exact ih (rest g q) (rest k r) w

theorem deletion_order (p : js.Perm ks)
    (c : Contracts m F js G) (d : Contracts m F ks H)
    (h : Matchings F) (g : Matchings G) (k : Matchings H) :
    G.root = H.root ∧ (endpoints G.top).Perm (endpoints H.top) ∧
      (endpoints G.bottom).Perm (endpoints H.bottom) :=
  ((c.quotient g).reorder p).unique (d.quotient k) h g k

end Qwe.Rauzy.PaperChord.Tour
