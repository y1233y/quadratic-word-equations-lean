import Qwe.PaperTourRank

/-! Relate the predicate formulation of a quotient to paths on points.
In each colour, connectivity of distinct survivors is exactly adjacency
in the quotient. No representation of the original frame by rows is
needed here. -/
namespace Qwe.Rauzy.PaperChord.Tour
open Diagram Marked

inductive Reach (m : Place) (js : List Nat) (E : List Pair) : Point → Point → Prop
  | refl (x) : Reach m js E x x
  | edge {x y} : (x,y) ∈ E → Reach m js E x y
  | pair {i} : i ∈ js → Reach m js E (m i false) (m i true)
  | symm {x y} : Reach m js E x y → Reach m js E y x
  | trans {x y z} : Reach m js E x y → Reach m js E y z → Reach m js E x z

variable {m : Place} {js : List Nat} {F G : Frame} {ps : List Point}
  {E D : List Pair} {x y z : Point} {P : Point → Prop}

theorem Reach.keeps (p : Reach m js E x y) (e : ConstantOn E P)
    (a : Across m js P) : P x ↔ P y := by
  induction p with
  | refl => rfl
  | edge g => exact e g
  | pair i => exact a _ i
  | symm _ h => exact h.symm
  | trans _ _ h k => exact h.trans k

theorem Reach.same (p : Reach m js E x y) :
    Reach m js E x z ↔ Reach m js E y z :=
  ⟨p.symm.trans,p.trans⟩

theorem anchored_iff :
    Anchored m js ps E ↔ ∀ x ∈ E.map Prod.fst, ∃ y ∈ ps, Reach m js E x y := by
  constructor
  · intro h
    let P := fun x => ∃ y ∈ ps, Reach m js E x y
    have e {u v} (p : Reach m js E u v) : P u ↔ P v :=
      ⟨fun ⟨z,mz,t⟩ => ⟨z,mz,p.symm.trans t⟩,fun ⟨z,mz,t⟩ => ⟨z,mz,p.trans t⟩⟩
    exact h P (fun _ _ a => e (.edge a)) (fun _ a => e (.pair a))
      (fun t e => ⟨_,e,.refl t⟩)
  · intro h P e a t x m
    obtain ⟨y,k,p⟩ := h x m
    exact (p.keeps e a).mpr (t _ k)

theorem traces_iff :
    Traces m js E D ↔ ∀ ⦃x y⦄, (x,y) ∈ D → Reach m js E x y := by
  constructor
  · intro h x y e
    have step := h (fun z => Reach m js E z y)
      (fun _ _ a => (Reach.edge a).same) (fun _ a => (Reach.pair a).same) e
    exact step.mpr (.refl _)
  · intro h P e a _ _ d
    exact (h d).keeps e a

theorem Quotient.extend (c : Quotient m F js G) (r : Matchings F)
    (t : Matchings G) (b : Bool) (e : ConstantOn (endpoints (G.row b)) P) :
    ∃ Q, ConstantOn (endpoints (F.row b)) Q ∧ Across m js Q ∧
      ∀ x ∈ G.points, Q x ↔ P x := by
  induction js generalizing F with
  | nil =>
    have z : F.points.Perm G.points := c.points
    refine ⟨P,?_,by simp [Across],fun _ _ => Iff.rfl⟩
    cases b
    · exact fun _ _ a => e ((base_perm r.top t.top z c.top).mem_iff.mp a)
    · exact fun _ _ a => e ((base_perm r.bottom t.bottom z c.bottom).mem_iff.mp a)
  | cons i js ih =>
    obtain ⟨H,cut,mat,pts⟩ := contract_one r c.points (c.root ▸ t.root) c.up c.down
    have g := mat.reg
    have rest : Quotient m H js G :=
      ⟨c.root.trans cut.root.symm,pts,c.up.drop cut.top r.top c.points,
        c.down.drop cut.bottom r.bottom c.points,c.top.drop cut.top r.top c.points t.top,
        c.bottom.drop cut.bottom r.bottom c.points t.bottom⟩
    obtain ⟨R,ok,each,live⟩ := ih rest mat
    have s : Joins (m i false) (m i true) (endpoints (F.row b)) (endpoints (H.row b)) := by
      cases b
      · exact cut.top
      · exact cut.bottom
    have pf : Perfect F.points (endpoints (F.row b)) := by
      cases b
      · exact r.top
      · exact r.bottom
    obtain ⟨Q,con,eq,holds⟩ := s.extend pf ok
    have sub (x) (hx : x ∈ pins m js ++ G.points) : Q x ↔ R x := by
      apply holds
      simp only [endpoints,List.map_map,Function.comp_def]
      exact (g.row_support b).mem_iff.mpr (rest.points.mem_iff.mpr hx)
    refine ⟨Q,con,?_,fun x mx =>
      (sub x (List.mem_append_right _ mx)).trans (live x mx)⟩
    intro j mj
    rcases List.mem_cons.mp mj with rfl|mj
    · exact eq
    have eq' (d : Bool) := sub (m j d) (List.mem_append_left _
      (pin_mem.mpr ⟨j,mj,d,rfl⟩))
    exact (eq' _).trans ((each _ mj).trans (eq' _).symm)


/-- Between two different surviving points, connectivity in the old
matching together with the deleted pairs is exactly the new edge. -/
theorem Quotient.edge_iff (q : Quotient m F js G) (r : Matchings F)
    (t : Matchings G) (b : Bool) (hx : x ∈ G.points) (hy : y ∈ G.points)
    (ne : x ≠ y) :
    (x,y) ∈ endpoints (G.row b) ↔ Reach m js (endpoints (F.row b)) x y := by
  have matching : Perfect G.points (endpoints (G.row b)) := by
    cases b
    · exact t.top
    · exact t.bottom
  constructor
  · cases b
    · exact fun e => traces_iff.mp q.top e
    · exact fun e => traces_iff.mp q.bottom e
  intro h
  let a := partner (endpoints (G.row b)) x
  have edge : (x,a) ∈ endpoints (G.row b) := by
    obtain ⟨⟨u,v⟩,e,rfl⟩ := List.mem_map.mp (matching.support.mem_iff.mpr hx)
    change (u,partner (endpoints (G.row b)) u) ∈ _
    rw [matching.get e]; exact e
  let P : Point → Prop := fun z => z = x ∨ z = a
  have close {u v} (e : (u,v) ∈ endpoints (G.row b)) (z : P u) : P v := by
    rcases z with rfl|rfl
    · exact .inr ((matching.get e).symm.trans (matching.get edge))
    · exact .inl ((matching.get e).symm.trans (matching.get (matching.paired edge).2))
  have closed : ConstantOn (endpoints (G.row b)) P :=
    fun _ _ e => ⟨close e,close (matching.paired e).2⟩
  obtain ⟨Q,u,d,v⟩ := q.extend r t b closed
  have yes := (v y hy).mp ((h.keeps u d).mp ((v x hx).mpr (.inl rfl)))
  exact (yes.resolve_left ne.symm).symm ▸ edge

/-- The two graph hypotheses of §6.2: every component of each
matching plus J has a surviving point, and every quotient edge
connects two points of one such component. -/
theorem quotient_iff :
    Quotient m F js G ↔ G.root = F.root ∧ F.points.Perm (pins m js ++ G.points) ∧
      ∀ b, (∀ x ∈ (endpoints (F.row b)).map Prod.fst, ∃ y ∈ G.points,
        Reach m js (endpoints (F.row b)) x y) ∧
        ∀ ⦃x y⦄, (x,y) ∈ endpoints (G.row b) → Reach m js (endpoints (F.row b)) x y := by
  constructor
  · intro q
    refine ⟨q.root,q.points,?_⟩
    intro b
    cases b
    · exact ⟨anchored_iff.mp q.up,traces_iff.mp q.top⟩
    · exact ⟨anchored_iff.mp q.down,traces_iff.mp q.bottom⟩
  · rintro ⟨root,pts,hit⟩
    exact ⟨root,pts,anchored_iff.mpr (hit false).1,anchored_iff.mpr (hit true).1,
      traces_iff.mpr (hit false).2,traces_iff.mpr (hit true).2⟩

/-- A deletion set without interior cycles suffices. If its compact
diagram is connected, build the matrix and all principal formulas. -/
theorem rank_of_deletion (h : Matchings F) (s : F.points.Perm (pins m js ++ ps))
    (root : F.root ∈ ps)
    (reach : ∀ b, ∀ x ∈ (endpoints (F.row b)).map Prod.fst, ∃ y ∈ ps,
      Reach m js (endpoints (F.row b)) x y) :
    ∃ G, Matchings G ∧ G.points.Perm ps ∧ Contracts m F js G ∧
      (∀ b x y, x ∈ ps → y ∈ ps → x ≠ y →
        ((x,y) ∈ endpoints (G.row b) ↔ Reach m js (endpoints (F.row b)) x y)) ∧
      ((classes G).length = 1 →
        ∃ (l : Tour) (D : Chords.Diagram (up l).length),
          G.points.length = 2*l.length ∧ (up l).Perm js ∧
          Closed m F.root l ∧ Presents F m l ∧ Presents G m (bare l) ∧
          Chart D (up l).get (word l) ∧ Formula F l.length D ∧
          Restorations m F l D (up l).get) := by
  obtain ⟨G,t,p,c,q⟩ := exists_quotient h s root (anchored_iff.mpr (reach false))
    (anchored_iff.mpr (reach true))
  exact ⟨G,t,p,c,fun b _ _ a d => q.edge_iff h t b
    (p.mem_iff.mpr a) (p.mem_iff.mpr d),quotient_rank h t q⟩

end Qwe.Rauzy.PaperChord.Tour
