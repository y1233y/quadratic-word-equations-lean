import Qwe.PaperTourDisplay
import Qwe.PaperReconstructCycles

/-! §6.2. A state on the quotient lifts by expanding the alternating
paths and adjoining the removed pairs to both auxiliary matchings.
The lifted state is specified on the original points, with the two
head finishes and all directed gap labels fixed. -/
namespace Qwe.Rauzy.PaperChord.Tour
open Diagram Diagram.Reconstruct Diagram.Trace

variable {m n : Place} {F G H : Frame} {s t : State} {js : List Nat}
  {x y a b u v : Point} {E D K V : List Pair} {ps l : List Point}

/-- Each deleted pair occurs once here, and in both directions in
the corresponding auxiliary matching. -/
def removed (m : Place) (js : List Nat) : List Pair := js.map fun i => (m i false,m i true)

/-- Both orientations of every pair for lookup in a matching. -/
def arcs (M : List Pair) : List Pair := M.flatMap fun p => mates p.1 p.2

private theorem arcs_cons (i : Nat) :
    arcs (removed m (i::js)) = mates (m i false) (m i true) ++ arcs (removed m js) := rfl

private theorem arcs_points (m : Place) (js : List Nat) :
    (arcs (removed m js)).map Prod.fst = pins m js := by
  induction js with
  | nil => rfl
  | cons i js ih => simp only [arcs_cons,List.map_append,ih]; rfl

private theorem change_edges (p : Alternates E D a l b) (e : E.Perm K) (d : D.Perm V) :
    Alternates K V a l b := by
  induction p with
  | done => exact .done
  | step h k _ ih => exact .step (e.mem_iff.mp h) (d.mem_iff.mp k) ih

/-- In an alternating path expand the edge u-v, in whichever direction
it is traversed. The path uses this edge exactly when it visits u. -/
private theorem splice {tail : List Pair}
    (old : K.Perm (mates x u ++ mates y v ++ tail)) (new : E.Perm (mates u v ++ tail))
    (matchE : Perfect ps E) (p : Alternates E D a l b) (nd : l.Nodup) :
    ∃ w, Alternates K (mates x y ++ D) a w b ∧
      w.Perm (if u ∈ l then x::y::l else l) := by
  induction p with
  | done => exact ⟨[],.done,by simp⟩
  | @step r s t z l e d p ih =>
    obtain ⟨nr,rest⟩ := List.nodup_cons.mp nd
    obtain ⟨ns,sub⟩ := List.nodup_cons.mp rest
    obtain ⟨w,path,perm⟩ := ih sub
    have k : (s,t) ∈ mates x y ++ D := List.mem_append_right _ d
    have uv : (u,v) ∈ E := new.mem_iff.mpr List.mem_cons_self
    by_cases head : r = u
    · subst r
      have eq : s = v := (matchE.get e).symm.trans (matchE.get uv)
      subst s
      rw [ite_eq_right (fun h => nr (List.mem_cons_of_mem _ h))] at perm
      have left : (u,x) ∈ K := old.mem_iff.mpr (by simp [mates])
      have right : (y,v) ∈ K := old.mem_iff.mpr (by simp [mates])
      refine ⟨_,.step left List.mem_cons_self (.step right k path),?_⟩
      rw [ite_eq_left List.mem_cons_self]
      exact (List.Perm.cons _ (.cons _ (.cons _ (.cons _ perm)))).trans
        ((List.Perm.swap _ _ _).trans (.cons _ (.swap _ _ _)))
    by_cases second : s = u
    · subst s
      have eq : r = v := (matchE.get (matchE.paired e).2).symm.trans (matchE.get uv)
      subst r
      rw [ite_eq_right ns] at perm
      have left : (v,y) ∈ K := old.mem_iff.mpr (by simp [mates])
      have right : (x,u) ∈ K := old.mem_iff.mpr (by simp [mates])
      have mid : (y,x) ∈ mates x y ++ D := by simp [mates]
      refine ⟨_,.step left mid (.step right k path),?_⟩
      rw [ite_eq_left (List.mem_cons_of_mem _ List.mem_cons_self)]
      exact (List.Perm.cons _ (.cons _ (.cons _ (.cons _ perm)))).trans
        ((List.Perm.swap _ _ _).trans ((List.Perm.cons _ (.swap _ _ _)).trans (.swap _ _ _)))
    have original : (r,s) ∈ K := by
      rcases List.mem_append.mp (new.mem_iff.mp e) with g|g
      · simp [mates,head,second] at g
      exact old.mem_iff.mpr (List.mem_append_right _ g)
    refine ⟨_,.step original k path,?_⟩
    simp only [List.mem_cons,Ne.symm head,Ne.symm second,false_or]
    split <;> rename_i used
    · rw [ite_eq_left used] at perm
      exact (List.Perm.cons _ (.cons _ perm)).trans
        (List.perm_append_comm_assoc [r,s] [x,y] l)
    · rw [ite_eq_right used] at perm
      exact .cons _ (.cons _ perm)

private theorem lift_one (j : Joins x y K E) (matchE : Perfect ps E) (nd : ps.Nodup)
    (walk : ∃ l, l.Perm ps ∧ Alternates E D a l a) :
    ∃ w, w.Perm (x::y::ps) ∧ Alternates K (mates x y ++ D) a w a := by
  obtain ⟨u,v,r,old,new⟩ := j
  obtain ⟨l,p,c⟩ := walk
  obtain ⟨w,t,f⟩ := splice old new matchE c (p.symm.nodup nd)
  have seen : u ∈ l := p.mem_iff.mpr (matchE.support.mem_iff.mp
    (List.mem_map_of_mem (f := Prod.fst) (new.mem_iff.mpr List.mem_cons_self)))
  rw [ite_eq_left seen] at f
  exact ⟨w,f.trans (.cons _ (.cons _ p)),t⟩

private theorem Quotient.expand_cycle (q : Quotient m F js G) (r : Matchings F)
    (g : Matchings G) (side : Bool) (c : single G.points (G.row side) D a) :
    single F.points (F.row side) (arcs (removed m js) ++ D) a := by
  induction js generalizing F with
  | nil =>
    have pm : F.points.Perm G.points := q.points
    have e : (endpoints (G.row side)).Perm (endpoints (F.row side)) := by
      cases side
      · exact (base_perm r.top g.top pm q.top).symm
      · exact (base_perm r.bottom g.bottom pm q.bottom).symm
    obtain ⟨l,p,w⟩ := c
    exact ⟨l,p.trans pm.symm,change_edges w e .rfl⟩
  | cons i js ih =>
    obtain ⟨H,cut,mat,pts⟩ := contract_one r q.points (q.root ▸ g.root) q.up q.down
    have rest : Quotient m H js G :=
      ⟨q.root.trans cut.root.symm,pts,q.up.drop cut.top r.top q.points,
        q.down.drop cut.bottom r.bottom q.points,q.top.drop cut.top r.top q.points g.top,
        q.bottom.drop cut.bottom r.bottom q.points g.bottom⟩
    have j : Joins (m i false) (m i true) (endpoints (F.row side)) (endpoints (H.row side)) := by
      cases side
      · exact cut.top
      · exact cut.bottom
    have p : Perfect H.points (endpoints (H.row side)) := by
      cases side
      · exact mat.top
      · exact mat.bottom
    obtain ⟨w,ord,h⟩ := lift_one j p mat.reg.top (ih rest mat)
    rw [arcs_cons,List.append_assoc]
    exact ⟨w,ord.trans cut.points.symm,h⟩

private theorem inventory_row {l : Row} {c : Cell} {ns : List Nat}
    (p : (names l).Perm (c.name::ns)) :
    (pairs n l).Perm (mates (entry n c) (exit n c) ++ arcs (removed n ns)) := by
  have rest : arcs (removed n ns) = ns.flatMap (fun i => mates (n i false) (n i true)) := by
    simp [arcs,removed,List.flatMap_map]
  rw [rest]
  apply List.Perm.trans (p.flatMap_right (fun i => mates (n i false) (n i true)))
  rw [List.flatMap_cons]
  apply List.Perm.append_right
  cases e : c.sign
  · simp [entry,exit,e]
  · simp only [entry,exit,e,Bool.not_true]
    exact List.Perm.swap _ _ []

/-- The same list of noninitial pairs works in the two readings. -/
private theorem inventory (p : Trace.Good G n t) :
    ∃ M, (auxiliary n G.root t.1).Perm
            (close G.root (tip G n t false) (Trace.origin G n t) (tip G n t true) M) ∧
      (auxiliary n G.root t.2).Perm
            (close G.root (tip G n t true) (Trace.origin G n t) (tip G n t false) M) := by
  obtain ⟨x,y,u,v,top,bot,ne⟩ := opposed p.d false
  change t.1 = x :: u at top
  change t.2 = y :: v at bot
  have order := p.v.2
  rw [top,bot] at order
  change (x.name :: names u).Perm (y.name :: names v) at order
  have mem : y.name ∈ names u :=
    (List.mem_cons.mp (order.mem_iff.mpr List.mem_cons_self)).resolve_left ne.symm
  obtain ⟨a,b,h⟩ := List.mem_iff_append.mp mem
  have left : (names u).Perm (y.name::(a++b)) := h ▸ List.perm_middle
  have right : (names v).Perm (x.name::(a++b)) :=
    (order.symm.trans ((left.cons x.name).trans (.swap _ _ _))).cons_inv
  have same := p.dis.meet
  rw [top,bot] at same
  change entry n x = entry n y at same
  refine ⟨removed n (a++b),?_,?_⟩
  · simp only [auxiliary,close,tip,Trace.origin,side,Bool.false_eq_true,ite_false,
      ite_true,top,bot,initial,List.tail_cons,same]
    exact (inventory_row left).append_left _
  · simp only [auxiliary,close,tip,Trace.origin,side,Bool.false_eq_true,ite_false,
      ite_true,top,bot,initial,List.tail_cons]
    exact (inventory_row right).append_left _

private theorem add_arcs {M : List Pair} {z h : Point}
    (r : D.Perm (close z a h b M)) (J : List Pair) :
    (arcs J ++ D).Perm (close z a h b (J ++ M)) := by
  apply (r.append_left (arcs J)).trans
  change (arcs J ++ (mates z a ++ (mates h b ++ arcs M))).Perm
    (mates z a ++ (mates h b ++ arcs (J ++ M)))
  rw [show arcs (J ++ M) = arcs J ++ arcs M from List.flatMap_append]
  exact (List.perm_append_comm_assoc ..).trans
    (List.Perm.append_left _ (List.perm_append_comm_assoc ..))

/-- A quotient state with all removed pairs restored. The equations for
the auxiliary matchings say exactly that the new pairs are noninitial. -/
structure Restoration (m : Place) (js : List Nat) (F G : Frame)
    (p n : Place) (s t : State) : Prop where
  full : Trace.Good F p s
  small : Trace.Good G n t
  start : Trace.origin F p s = Trace.origin G n t
  heads : ∀ b, tip F p s b = tip G n t b
  joined : ∀ b, (auxiliary p F.root (side s b)).Perm
    (arcs (removed m js) ++ auxiliary n G.root (side t b))

/-- §6.2, converse. The original frame may carry any consistent directed
gap labels. The two row traversals of the quotient expand independently
and use exactly the same added matching. No particular display on the
original frame is part of the hypotheses. -/
theorem Quotient.lift_state (q : Quotient m F js G) (r : Matchings F)
    (top : symmetric F.top) (bot : symmetric F.bottom) (tgt : Trace.Good G n t) :
    ∃ s p, Restoration m js F G p n s t := by
  have g := matchings_of_display tgt.reg tgt.dis tgt.d
  obtain ⟨M,up,dn⟩ := inventory tgt
  have c := add_arcs up (removed m js)
  have d := add_arcs dn (removed m js)
  rw [q.root] at c d
  have cover : ((close F.root (tip G n t false) (Trace.origin G n t) (tip G n t true)
      (removed m js ++ M)).map Prod.fst).Perm F.points := by
    apply (c.symm.map Prod.fst).trans
    rw [List.map_append,arcs_points]
    have v : ((auxiliary n F.root t.1).map Prod.fst).Perm G.points := by
      rw [←q.root]
      exact (tgt.aux false).support
    exact (v.append_left _).trans q.points.symm
  have expand (b : Bool) :
      single F.points (F.row b)
        (arcs (removed m js) ++ auxiliary n F.root (side t b)) (tip G n t b) := by
    obtain ⟨l,_,ord,w⟩ := tgt.dis.cycle tgt.reg b (nonempty tgt.d b)
    have ok := q.expand_cycle (a := tip G n t b)
      (D := auxiliary n G.root (side t b)) r g b ⟨l,ord,w⟩
    rw [q.root] at ok
    exact ok
  obtain ⟨l,ord,tl⟩ := expand false
  obtain ⟨w,perm,bl⟩ := expand true
  obtain ⟨s,p,v,e,disp,h,a,b,line,row,_,_,_⟩ :=
    recover r.reg top bot cover ⟨l,ord,change_edges tl .rfl c⟩ ⟨w,perm,change_edges bl .rfl d⟩
  refine ⟨s,p,⟨r.reg,disp,v,e⟩,tgt,h,?_,?_⟩
  · intro side
    cases side
    · exact a
    · exact b
  · intro side
    rw [q.root]
    cases side
    · exact line.trans c.symm
    · exact row.trans d.symm

namespace Restoration
variable {p : Place}

/-- At any surviving point both matchings restrict to those of the
given state. At any deleted pair they have the prescribed partner. -/
theorem restrict (e : Restoration m js F G p n s t) (b : Bool) (x : Point)
    (mx : x ∈ G.points) : A F p s b x = A G n t b x := by
  obtain ⟨⟨u,v⟩,mem,rfl⟩ := List.mem_map.mp ((e.small.aux b).support.mem_iff.mpr mx)
  exact ((e.full.aux b).get ((e.joined b).mem_iff.mpr
    (List.mem_append_right _ mem))).trans ((e.small.aux b).get mem).symm

theorem added (e : Restoration m js F G p n s t) (b : Bool) (i : Nat) (hi : i ∈ js) :
    A F p s b (m i false) = m i true := by
  apply (e.full.aux b).get
  apply (e.joined b).mem_iff.mpr
  apply List.mem_append_left
  exact List.mem_flatMap.mpr ⟨(m i false,m i true),List.mem_map_of_mem
    (f := fun j => (m j false,m j true)) hi,List.mem_cons_self⟩

/-- Re-reading the quotient after removal recovers the original signed
rows up to their names and reference signs. -/
theorem read_back (e : Restoration m js F G p n s t)
    {n' : Place} {t' : State} (again : Trace.Good G n' t')
    (same : ∀ x ∈ G.points, L F p s x = L G n' t' x)
    (head : tip F p s false = tip G n' t' false) : Equivalent t t' :=
  Reconstruct.unique e.small again
    (fun x mx => (e.restrict true x mx).symm.trans (same x mx))
    ((e.heads false).symm.trans head)

end Restoration

/-- Expanding the paths and contracting them back preserves the
matching coordinates on the surviving points. These coordinates have
a unique reading on the quotient up to the allowed equivalence. -/
theorem Quotient.lift_and_read (q : Quotient m F js G) (r : Matchings F)
    (top : symmetric F.top) (bot : symmetric F.bottom) (tgt : Trace.Good G n t) :
    ∃ s p, Restoration m js F G p n s t ∧
      (∀ b i, i ∈ js → A F p s b (m i false) = m i true) ∧
      (∀ b x, x ∈ G.points → A F p s b x = A G n t b x) ∧
      (∀ t' n', Trace.Good G n' t' →
        (∀ x ∈ G.points, L F p s x = L G n' t' x) →
        tip F p s false = tip G n' t' false → Equivalent t t') := by
  obtain ⟨s,p,e⟩ := q.lift_state r top bot tgt
  exact ⟨s,p,e,e.added,e.restrict,fun _ _ => e.read_back⟩

end Qwe.Rauzy.PaperChord.Tour
