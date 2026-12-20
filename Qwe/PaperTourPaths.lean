import Qwe.PaperTourSplice

/-! Contraction without choosing or ordering the expanded paths.
A union of components of a matching and the deleted pairs is precisely
a predicate constant across both kinds of edges. A component meeting
no surviving point is a forbidden alternating cycle. -/
namespace Qwe.Rauzy.PaperChord.Tour
open Diagram

def ConstantOn (E : List Pair) (P : Point → Prop) :=
  ∀ ⦃x y⦄, (x,y) ∈ E → (P x ↔ P y)

def Across (m : Place) (js : List Nat) (P : Point → Prop) :=
  ∀ i ∈ js, P (m i false) ↔ P (m i true)

/-- Each component contains a survivor. -/
def Anchored (m : Place) (js : List Nat) (ps : List Point) (E : List Pair) :=
  ∀ P, ConstantOn E P → Across m js P → (∀ x ∈ ps, P x) → ∀ x ∈ E.map Prod.fst, P x

/-- Endpoints of each quotient edge lie in one original component. -/
def Traces (m : Place) (js : List Nat) (E D : List Pair) :=
  ∀ P, ConstantOn E P → Across m js P → ConstantOn D P

structure Quotient (m : Place) (F : Frame) (js : List Nat) (G : Frame) : Prop where
  root : G.root = F.root
  points : F.points.Perm (pins m js ++ G.points)
  up : Anchored m js G.points (endpoints F.top)
  down : Anchored m js G.points (endpoints F.bottom)
  top : Traces m js (endpoints F.top) (endpoints G.top)
  bottom : Traces m js (endpoints F.bottom) (endpoints G.bottom)

variable {m : Place} {js : List Nat} {F G H : Frame} {x y a b : Point} {i : Nat}
  {E D T : List Pair} {ps vs : List Point}

private theorem hit (h : Perfect ps E) (mx : x ∈ ps) : (x,partner E x) ∈ E := by
  obtain ⟨⟨u,v⟩,e,rfl⟩ := List.mem_map.mp (h.support.mem_iff.mpr mx)
  change (u,partner E u) ∈ E
  rw [h.get e]; exact e

/-- For one matching the component of a vertex consists of it and
its partner. -/
private theorem class_const (h : Perfect ps E) (e : (x,y) ∈ E) :
    ConstantOn E (fun a => a = x ∨ a = y) := by
  have go {u v : Point} (p : (u,v) ∈ E) (k : u = x ∨ u = y) : v = x ∨ v = y := by
    rcases k with rfl|rfl
    · exact .inr ((h.get p).symm.trans (h.get e))
    · exact .inl ((h.get p).symm.trans (h.get (h.paired e).2))
  exact fun _ _ p => ⟨go p,go (h.paired p).2⟩

theorem base_perm (h : Perfect ps E) (g : Perfect vs D) (s : ps.Perm vs)
    (q : Traces m [] E D) : E.Perm D := by
  have sub : D ⊆ E := by
    rintro ⟨u,v⟩ e
    have mx := s.mem_iff.mpr (g.support.mem_iff.mp (List.mem_map_of_mem (f := Prod.fst) e))
    have he := hit h mx
    have eq := (q _ (class_const h he) (by simp [Across]) e).mp (.inl rfl)
    rw [eq.resolve_left (g.paired e).1.symm]
    exact he
  let f := fun x => (x,partner E x)
  have eq (l : List Pair) (t : l ⊆ E) : (l.map Prod.fst).map f = l := by
    rw [List.map_map]
    refine (List.map_congr_left ?_).trans (List.map_id l)
    rintro ⟨x,y⟩ mem
    exact Prod.ext rfl (h.get (t mem))
  have p := (h.support.trans (s.trans g.support.symm)).map f
  rw [eq _ (fun _ h => h),eq _ sub] at p
  exact p

private theorem extract (nd : (T.map Prod.fst).Nodup) (sub : T ⊆ E) :
    ∃ t, E.Perm (T ++ t) := by
  induction T generalizing E with
  | nil => exact ⟨E,.rfl⟩
  | cons e l ih =>
    obtain ⟨a,b,rfl⟩ := List.append_of_mem (sub List.mem_cons_self)
    have perm : (a ++ e :: b).Perm (e :: (a ++ b)) := List.perm_middle
    obtain ⟨out,rest⟩ := List.nodup_cons.mp nd
    have small : l ⊆ a ++ b := by
      intro i z
      have ne : i ≠ e := by
        rintro rfl
        exact out (List.mem_map_of_mem z)
      exact (List.mem_cons.mp (perm.mem_iff.mp (sub (List.mem_cons_of_mem _ z)))).resolve_left ne
    obtain ⟨u,p⟩ := ih rest small
    exact ⟨u,perm.trans (.cons _ p)⟩

private theorem apart (h : Perfect ps E)
    (s : ps.Perm (pins m (i::js) ++ vs)) (an : Anchored m (i::js) vs E) :
    partner E (m i false) ≠ m i true := by
  let x := m i false
  let y := m i true
  have nd : (x::y::(pins m js ++ vs)).Nodup := (h.support.trans s).nodup h.nd
  simp only [List.nodup_cons] at nd
  have away (a) (ha : a ∈ pins m js ++ vs) : ¬(a = x ∨ a = y) := by
    rintro (rfl|rfl)
    · exact nd.1 (List.mem_cons_of_mem _ ha)
    · exact nd.2.1 ha
  intro eq
  have hx : x ∈ E.map Prod.fst := (h.support.trans s).mem_iff.mpr List.mem_cons_self
  have edge := hit h (h.support.mem_iff.mp hx)
  rw [eq] at edge
  apply an (fun a => ¬(a = x ∨ a = y)) (fun _ _ e => not_congr (class_const h edge e)) ?_
    (fun _ a => away _ (List.mem_append_right _ a)) x hx
  · exact .inl rfl
  · intro j mj
    rcases List.mem_cons.mp mj with rfl|mj
    · exact iff_of_false (fun z => z (.inl rfl)) (fun z => z (.inr rfl))
    have ak (d : Bool) := away (m j d) (List.mem_append_left _
      (pin_mem.mpr ⟨j,mj,d,rfl⟩))
    exact iff_of_true (ak false) (ak true)

private theorem detach (h : Perfect ps E) (hx : x ∈ ps) (hy : y ∈ ps)
    (ne : x ≠ y) (apart : partner E x ≠ y) :
    ∃ D, Joins x y E D ∧ Paired D := by
  let a := partner E x
  let b := partner E y
  have ax : a ≠ x := (h.closed hx).2.1
  have by' : b ≠ y := (h.closed hy).2.1
  have xy : x ≠ b := fun e => apart ((congrArg (partner E) e).trans (h.closed hy).2.2)
  have ab : a ≠ b := fun e => ne ((h.closed hx).2.2.symm.trans
    ((congrArg (partner E) e).trans (h.closed hy).2.2))
  have ay : a ≠ y := apart
  have p : ((mates x a ++ mates y b).map Prod.fst).Nodup := by
    change [x,a,y,b].Nodup
    simp [ax.symm,by'.symm,ne,xy,ab,ay]
  have sub : mates x a ++ mates y b ⊆ E := by
    intro z hz
    have ex := hit h hx
    have ey := hit h hy
    simp only [mates,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl|rfl|rfl|rfl
    · exact ex
    · exact (h.paired ex).2
    · exact ey
    · exact (h.paired ey).2
  obtain ⟨t,q⟩ := extract p sub
  have dist := q.map Prod.fst |>.nodup h.nd
  change ([x,a,y,b] ++ t.map Prod.fst).Nodup at dist
  have out := (List.nodup_append.mp dist).2.2
  refine ⟨mates a b ++ t,⟨a,b,t,q,.rfl⟩,?_⟩
  intro c d e
  rcases List.mem_append.mp e with e|e
  · simp only [mates,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at e
    rcases e with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp [mates,ab,ab.symm]
  obtain ⟨cs,back⟩ := h.paired (q.mem_iff.mpr (List.mem_append_right _ e))
  refine ⟨cs,List.mem_append_right _ ?_⟩
  rcases List.mem_append.mp (q.mem_iff.mp back) with z|z
  · have hd : c ∈ [x,a,y,b] := by
      simp [mates] at z
      grind
    exact False.elim (out _ hd _ (List.mem_map_of_mem e) rfl)
  · exact z


theorem Joins.extend (s : Joins x y E D) (h : Perfect ps E)
    {P : Point → Prop} (u : ConstantOn D P) :
    ∃ Q, ConstantOn E Q ∧ (Q x ↔ Q y) ∧ ∀ a ∈ D.map Prod.fst, Q a ↔ P a := by
  obtain ⟨a,b,t,old,new⟩ := s
  have nd := (old.map Prod.fst).nodup h.nd
  change (x::a::y::b::t.map Prod.fst).Nodup at nd
  let Q := fun z => if z=x ∨ z=y then P a else P z
  have agree (z : Point) (hz : z ∈ D.map Prod.fst) : Q z ↔ P z := by
    have p := Joins.points (x := x) (y := y) (u := E) (v := D) ⟨a,b,t,old,new⟩
    have out := p.nodup h.nd
    simp only [List.nodup_cons,List.mem_cons] at out
    have ne : ¬(z = x ∨ z = y) := by grind
    simp [Q,ne]
  have mem (z : Point) (hz : z ∈ a::b::t.map Prod.fst) : z ∈ D.map Prod.fst :=
    (new.map Prod.fst).mem_iff.mpr hz
  have first : Q x ↔ Q a := by rw [agree a (mem _ (by simp))]; simp [Q]
  have later : Q y ↔ Q b := by
    rw [agree b (mem _ (by simp))]
    have ab : P a ↔ P b := u (new.mem_iff.mpr List.mem_cons_self)
    simpa [Q] using ab
  refine ⟨Q,?_,by simp [Q],agree⟩
  intro v w e
  rcases List.mem_append.mp (old.mem_iff.mp e) with z|z
  · simp only [mates,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false,
      Prod.mk.injEq] at z
    rcases z with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact first
    · exact first.symm
    · exact later
    · exact later.symm
  have e' : (v,w) ∈ D := new.mem_iff.mpr (List.mem_append_right _ z)
  have mt : v ∈ t.map Prod.fst := List.mem_map_of_mem z
  have mw : w ∈ t.map Prod.fst := by
    have e₁ := old.mem_iff.mp (h.paired e).2
    rcases List.mem_append.mp e₁ with back|back
    · simp [mates] at back
      simp only [List.nodup_cons,List.mem_cons] at nd
      grind
    · exact List.mem_map_of_mem back
  rw [agree v (mem v (by simp [mt])),agree w (mem w (by simp [mw]))]
  exact u e'

private theorem carry (s : Joins (m i false) (m i true) E D) (h : Perfect ps E)
    (t : ps.Perm (pins m (i::js) ++ vs)) {P : Point → Prop}
    (hp : ConstantOn D P) (ap : Across m js P) :
    ∃ Q, ConstantOn E Q ∧ Across m (i::js) Q ∧ ∀ x ∈ D.map Prod.fst, Q x ↔ P x := by
  obtain ⟨Q,c,v,k⟩ := s.extend h hp
  have pts : (D.map Prod.fst).Perm (pins m js ++ vs) :=
    (s.points.symm.trans (h.support.trans t)).cons_inv.cons_inv
  refine ⟨Q,c,?_,k⟩
  intro j hj
  rcases List.mem_cons.mp hj with rfl|hj
  · exact v
  have eq (d : Bool) := k (m j d) (pts.mem_iff.mpr (List.mem_append_left _
    (pin_mem.mpr ⟨j,hj,d,rfl⟩)))
  exact (eq _).trans ((ap _ hj).trans (eq _).symm)

theorem Anchored.drop (a : Anchored m (i::js) vs E)
    (s : Joins (m i false) (m i true) E D) (h : Perfect ps E)
    (t : ps.Perm (pins m (i::js) ++ vs)) : Anchored m js vs D := by
  intro P e c u z mz
  obtain ⟨Q,r,v,k⟩ := carry s h t e c
  have pts : (D.map Prod.fst).Perm (pins m js ++ vs) :=
    (s.points.symm.trans (h.support.trans t)).cons_inv.cons_inv
  exact (k z mz).mp (a Q r v (fun x mx =>
    (k x (pts.mem_iff.mpr (List.mem_append_right _ mx))).mpr (u x mx))
    z (s.points.mem_iff.mpr (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ mz))))

theorem Traces.drop (q : Traces m (i::js) E T)
    (s : Joins (m i false) (m i true) E D) (h : Perfect ps E)
    (t : ps.Perm (pins m (i::js) ++ vs)) (g : Perfect vs T) : Traces m js D T := by
  intro P e c x y f
  obtain ⟨Q,r,v,k⟩ := carry s h t e c
  have pts : (D.map Prod.fst).Perm (pins m js ++ vs) :=
    (s.points.symm.trans (h.support.trans t)).cons_inv.cons_inv
  have eq {x y : Point} (edge : (x,y) ∈ T) :=
    k x (pts.mem_iff.mpr (List.mem_append_right _ (g.support.mem_iff.mp
      (List.mem_map_of_mem (f := Prod.fst) edge))))
  exact (eq f).symm.trans ((q Q r v f).trans (eq (g.paired f).2))

def unlabel (l : List Pair) : List Arc := l.map fun e => (e.1,e.2,[])

@[simp] theorem unlabel_end (l : List Pair) : endpoints (unlabel l) = l := by
  simp [endpoints,unlabel,Function.comp_def]

theorem contract_one (h : Matchings F) (s : F.points.Perm (pins m (i::js) ++ ps))
    (root : F.root ∈ ps) (a : Anchored m (i::js) ps (endpoints F.top))
    (b : Anchored m (i::js) ps (endpoints F.bottom)) :
    ∃ H, Cut m F i H ∧ Matchings H ∧ H.points.Perm (pins m js ++ ps) := by
  have hx : m i false ∈ F.points := s.mem_iff.mpr List.mem_cons_self
  have hy : m i true ∈ F.points := s.mem_iff.mpr (List.mem_cons_of_mem _ List.mem_cons_self)
  have ne : m i false ≠ m i true := by
    have nd : (m i false :: m i true :: (pins m js ++ ps)).Nodup := s.nodup h.reg.top
    exact fun e => (List.nodup_cons.mp nd).1 (List.mem_cons.mpr (.inl e))
  obtain ⟨u,p,t⟩ := detach h.top hx hy ne (apart h.top s a)
  obtain ⟨v,q,d⟩ := detach h.bottom hx hy ne (apart h.bottom s b)
  let H : Frame := ⟨F.root,unlabel u,unlabel v⟩
  have cut : Cut m F i H := ⟨rfl,by simpa [H] using p,by simpa [H] using q⟩
  have pts : H.points.Perm (pins m js ++ ps) := (cut.points.symm.trans s).cons_inv.cons_inv
  have fit : Regular H := cut.regular h.reg
  have perfect (k : Bool) (pair : Paired (endpoints (H.row k))) :
      Perfect H.points (endpoints (H.row k)) :=
    ⟨by simpa [endpoints,Function.comp_def] using fit.row_support k,
     by simpa [endpoints,Function.comp_def] using fit.row_nodup k,pair⟩
  refine ⟨H,cut,⟨pts.mem_iff.mpr (List.mem_append_right _ root),perfect false ?_,
    perfect true ?_⟩,pts⟩
  · change Paired (endpoints (unlabel u)); rw [unlabel_end]; exact t
  · change Paired (endpoints (unlabel v)); rw [unlabel_end]; exact d

/-- Delete in any prescribed order. The two path conditions suffice:
neither interior cycles nor prior choices of paths are assumed. -/
theorem Quotient.contracts (q : Quotient m F js G) (h : Matchings F) (g : Matchings G) :
    Contracts m F js G := by
  induction js generalizing F with
  | nil =>
    have p : F.points.Perm G.points := q.points
    exact .done q.root (base_perm h.top g.top p q.top) (base_perm h.bottom g.bottom p q.bottom)
  | cons i js ih =>
    have root : F.root ∈ G.points := q.root ▸ g.root
    obtain ⟨H,cut,reg,s⟩ := contract_one h q.points root q.up q.down
    refine .step cut (ih ?_ reg)
    exact ⟨q.root.trans cut.root.symm,s,q.up.drop cut.top h.top q.points,
      q.down.drop cut.bottom h.bottom q.points,q.top.drop cut.top h.top q.points g.top,
      q.bottom.drop cut.bottom h.bottom q.points g.bottom⟩

end Qwe.Rauzy.PaperChord.Tour
