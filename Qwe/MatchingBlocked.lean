import Qwe.MatchingTransport
import Qwe.MatchingPerfect

/-! A tentative win with colliding new heads is exactly the root
    obstruction in the move formula. -/
namespace Qwe.Rauzy.Diagram

variable {x y : Cell} {w u v l l' : Row} {F : Frame} {m : Place}

private theorem head_diff {a b : Cell} {p q : Row} (ne : a.name ≠ b.name) :
    Distinct (a::p,b::q) :=
  ⟨a.name,b.name,names p,names q,rfl,rfl,ne⟩

private theorem right_hit {d : Bool} {g : Signed.Row} {c : Cell}
    (vld : Valid (x::w, y :: ((c::u) ++ ⟨x.name,d,g⟩ :: v))) : x.name ≠ c.name := by
  have nd := vld.2.nodup vld.1
  have h := (List.nodup_cons.mp (List.nodup_cons.mp nd).2).1
  intro e
  apply h
  change c.name ∈ names (u ++ ⟨x.name,d,g⟩ :: v)
  rw [← e]
  simp [names]

private theorem collision (m : Place) (z : Point) (vld : Valid (w,l)) (win : Win w l l')
    (bad : ¬ Distinct (w,l')) : initial m z l.tail = front m z w := by
  cases win with
  | @pos x y g w u v diff =>
    cases u with
    | nil => exact False.elim (bad (head_diff diff))
    | cons => exact False.elim (bad (head_diff (right_hit vld)))
  | @neg x y g w u v diff =>
    cases u with
    | nil => rfl
    | cons => exact False.elim (bad (head_diff (right_hit vld)))

theorem blocked (h : Displays F m (w,l)) (r : Regular F)
    (vld : Valid (w,l)) (win : Win w l l') :
    partner (auxiliary m F.root w)
      (partner (endpoints F.bottom) (front m F.root l)) = F.root ↔ ¬Distinct (w,l') := by
  have ne : w ≠ [] := by cases win <;> simp
  have gd := h.gap_perfect r true
  have ax := h.aux_perfect r false ne
  constructor
  · intro root ok
    obtain ⟨n,nh,f⟩ := top_formula h vld win ok
    have d : Distinct (w,l') := ok
    have mem := f.next
    have e : partner (endpoints F.bottom) (front m F.root l) = initial n F.root l' := by
      obtain ⟨a,as,eq,g⟩ := f.gap
      exact gd.get (List.mem_map_of_mem (f := fun x : Arc => (x.1,x.2.1)) g)
    rw [e] at root
    have bad : front n F.root l' = F.root := (ax.get mem).symm.trans root
    have nd := nh.aux_perfect r true (by cases l' with
      | nil => obtain ⟨_,_,_,_,_,h,_⟩ := d; contradiction
      | cons => simp [side])
    exact (nd.paired (x := F.root) (y := front n F.root l') List.mem_cons_self).1 bad.symm
  · intro bad
    have e : partner (endpoints F.bottom) (front m F.root l) = initial m F.root l.tail := by
      apply gd.get
      have p := h.bottom.map (fun x : Arc => (x.1,x.2.1))
      apply p.mem_iff.mp
      cases win <;> exact List.mem_cons_self
    rw [e,collision m F.root vld win bad]
    exact ax.get (List.mem_cons_of_mem _ List.mem_cons_self)

private theorem head_pair {a : Cell} (h : a.name ∈ names w) :
    (entry m a,exit m a) ∈ auxiliary m F.root (x::w) := by
  apply List.mem_append_right
  apply List.mem_flatMap.mpr
  refine ⟨a.name,h,?_⟩
  cases e : a.sign <;> simp [entry,exit,mates,e]

private theorem no_repeat {c : Cell}
    (h : Displays F m (x::w, y::c::u)) (r : Regular F) (vld : Valid (x::w,y::c::u))
    (hy : x.name ≠ y.name) (hc : x.name ≠ c.name) : entry m c ≠ entry m y := by
  have ax := h.aux_perfect r false (by simp [side])
  have nd := (h.bottom.map Prod.fst).symm.nodup r.bottom
  have yc : exit m y ≠ exit m c := by
    intro e
    have miss := (List.nodup_cons.mp nd).1
    apply miss
    change exit m y ∈ initial m F.root (c::u) :: exit m c :: _
    rw [e]
    exact List.mem_cons_of_mem _ List.mem_cons_self
  have my : y.name ∈ names w := by
    have mem : y.name ∈ names (x::w) := vld.2.mem_iff.mpr List.mem_cons_self
    exact (List.mem_cons.mp mem).resolve_left (Ne.symm hy)
  have mc : c.name ∈ names w := by
    have mem : c.name ∈ names (x::w) :=
      vld.2.mem_iff.mpr (List.mem_cons_of_mem _ List.mem_cons_self)
    exact (List.mem_cons.mp mem).resolve_left (Ne.symm hc)
  intro e
  have py := ax.get (head_pair (a := y) (F := F) (x := x) my)
  have pc := ax.get (head_pair (a := c) (F := F) (x := x) mc)
  rw [e] at pc
  exact yc (py.symm.trans pc)

/-- When the old gap returns to the old common start, a permitted
    win leaves the whole losing row, including gap directions, intact. -/
theorem identity_of_loop (h : Displays F m (w,l)) (r : Regular F)
    (vld : Valid (w,l)) (win : Win w l l') (ok : Distinct (w,l'))
    (loop : initial m F.root l.tail = initial m F.root l) : l' = l := by
  cases win with
  | @pos x y g w u v diff =>
    cases u with
    | nil => rfl
    | cons => exact False.elim (no_repeat h r vld diff (right_hit vld) loop)
  | @neg x y g w u v diff =>
    cases u with
    | nil =>
      obtain ⟨a,b,_,_,ha,hb,d⟩ := ok
      exact False.elim (d ((List.cons.inj ha).1.symm.trans (List.cons.inj hb).1))
    | cons => exact False.elim (no_repeat h r vld diff (right_hit vld) loop)

end Qwe.Rauzy.Diagram
