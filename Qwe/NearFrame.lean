import Qwe.NearSeed

/-! The four marked cells and positive rotations for §14.1. This
step places no restriction on the orders of the remaining names. -/
namespace Qwe.Rauzy.Near

variable {s : State} {u : Row} {z : Bool} {i : Nat}

def keepFour (i : Nat) : Bool := decide (i ∈ [0,2,3,4])

private theorem discard (v : Proper s) (h : blank s = normal z u) :
    u.filter (fun x => keepFour x.name) = [] := by
  have vd := (blank_valid s).mpr v.1
  rw [h] at vd
  have nd := vd.1
  apply List.filter_eq_nil_iff.mpr
  intro x hx bad
  have mem : x.name ∈ u.map Cell.name := List.mem_map_of_mem hx
  simp [keepFour] at bad
  cases z <;> simp [normal,A,B₀,C₀,D,Z,names,List.nodup_append] at nd <;> grind

theorem restore_labels (b : Bool) (r : Row)
    (labels : ∀ x ∈ r, x.gap = [(.con (Projection.label b x.name),false)]) :
    (r.map blankCell).map (stamp b) = r := by
  rw [List.map_map]
  conv => rhs; rw [←List.map_id (l := r)]
  apply List.map_congr_left
  intro x hx
  simp only [Function.comp_apply,stamp,blankCell,←labels x hx,id]

private theorem start_cells (h : blank s = normal z u) :
    (∃ x l, s.1 = x::l ∧ blankCell x = A) ∧
    (∃ x l, s.2 = x::l ∧ blankCell x = D) := by
  obtain ⟨x,l,eq,ex,_⟩ := List.map_eq_cons_iff.mp (congrArg Prod.fst h)
  obtain ⟨y,r,er,ey,_⟩ := List.map_eq_cons_iff.mp (congrArg Prod.snd h)
  exact ⟨⟨x,l,eq,ex⟩,y,r,er,ey⟩

/-- The standard numbering A=0, B=2, C=3, D=4. The projection,
the two heads, the last bottom name and the two negative names
suffice for list adjustment. We need no clique, prescribed order
of the positive names or assumption that parallel edges are absent. -/
structure MarkerFrame (s : State) : Prop where
  topHead : ∃ x l, s.1 = x::l ∧ blankCell x = A
  bottomHead : ∃ x l, s.2 = x::l ∧ blankCell x = D
  bottomEnd : ∃ x l, s.2 = l ++ [x] ∧ blankCell x = A
  projected : blank (restrictTo keepFour s) = ([A,B₀,C₀,D],[D,B₁,C₁,A])
  upper : ∀ x ∈ s.1, x.sign = false
  lower : ∀ x ∈ s.2, x.name ≠ 2 → x.name ≠ 3 → x.sign = false

theorem MarkerFrame.expand_seed (frm : MarkerFrame s) (v : Proper s) :
    ∃ d : Expansion, expandState d seed = s := by
  obtain ⟨x,l,p,a⟩ := frm.topHead
  obtain ⟨y,r,q,b⟩ := frm.bottomHead
  have ru : Plus.Ready keepFour s.1 := ⟨x,l,p,by
    rw [show x.name = 0 from congrArg Cell.name a]; rfl⟩
  have rd : Plus.Ready keepFour s.2 := ⟨y,r,q,by
    rw [show y.name = 4 from congrArg Cell.name b]; rfl⟩
  obtain ⟨t,d,m⟩ := Projection.project keepFour v.1 v.2.1 ru rd
  have eq : blank t = ([A,B₀,C₀,D],[D,B₁,C₁,A]) := by
    rw [←m.blank_restrict]
    exact frm.projected
  have st : seed = t := by
    apply Prod.ext
    · exact (congrArg (List.map (stamp false)) (congrArg Prod.fst eq).symm).trans
        (restore_labels _ _ m.topLabels)
    · exact (congrArg (List.map (stamp true)) (congrArg Prod.snd eq).symm).trans
        (restore_labels _ _ m.bottomLabels)
  exact ⟨d,st.symm ▸ m.exactRows⟩


private theorem end_cell (h : blank s = normal z u) :
    ∃ x l, s.2 = l ++ [x] ∧ blankCell x = A := by
  have k : s.2.map blankCell =
      (D :: ((if z then [Z] else []) ++ B₁ :: (u.reverse ++ [C₁]))) ++ [A] := by
    rw [show s.2.map blankCell = _ from congrArg Prod.snd h]
    simp [normal]
  obtain ⟨l,r,p,_,q⟩ := List.map_eq_append_iff.mp k
  obtain ⟨x,r',e,b,eq⟩ := List.map_eq_cons_iff.mp q
  obtain rfl : r' = [] := by simpa using eq
  exact ⟨x,l,p.trans (congrArg (l ++ ·) e),b⟩

private theorem upper_false (h : blank s = normal z u) (pos : ∀ x ∈ u, x.sign = false)
    (x : Cell) (m : x ∈ s.1) : x.sign = false := by
  have mem : blankCell x ∈ (normal z u).1 := h ▸ List.mem_map_of_mem m
  suffices ∀ y ∈ (normal z u).1, y.sign = false from this (blankCell x) mem
  cases z <;> simp [normal,A,B₀,C₀,D,Z] <;> grind

private theorem lower_false (h : blank s = normal z u) (pos : ∀ x ∈ u, x.sign = false)
    (x : Cell) (m : x ∈ s.2) (n₂ : x.name ≠ 2) (n₃ : x.name ≠ 3) : x.sign = false := by
  have mem : blankCell x ∈ (normal z u).2 := h ▸ List.mem_map_of_mem m
  suffices ∀ y ∈ (normal z u).2, y.name ≠ 2 → y.name ≠ 3 → y.sign = false from this (blankCell x) mem n₂ n₃
  cases z <;> simp [normal,A,B₁,C₁,D,Z] <;> grind

theorem markerFrame_normal (v : Proper s) (h : blank s = normal z u)
    (pos : ∀ x ∈ u, x.sign = false) : MarkerFrame s := by
  refine ⟨(start_cells h).1,(start_cells h).2,end_cell h,?_,upper_false h pos,lower_false h pos⟩
  rw [blank_restrictTo,h]
  have c := discard v h
  cases z <;> simp only [restrictTo,normal,Bool.false_eq_true,ite_false,ite_true,
    List.filter_append,List.filter_reverse,c,List.filter_cons,List.filter_nil,
    List.reverse_nil,List.nil_append] <;> rfl

theorem frame_normal (v : Proper s) (h : blank s = normal z u)
    (pos : ∀ x ∈ u, x.sign = false) : ∃ d : Expansion, expandState d seed = s :=
  (markerFrame_normal v h pos).expand_seed v

theorem MarkerFrame.rotate (frm : MarkerFrame s) (v : Proper s)
    (hi : i ∈ names s.1) (n₀ : i ≠ 0)
    (n₂ : i ≠ 2) (n₃ : i ≠ 3) :
    ∃ x y z : Cell, ∃ q r l : Row, s = (x::l,(q ++ y::r) ++ [z]) ∧
      x.name = 0 ∧ x.sign = false ∧ y.name = i ∧ y.sign = false ∧
      z.name = x.name ∧ z.sign = x.sign ∧ signAt (x::l) i = false := by
  obtain ⟨x,l,p,a⟩ := frm.topHead
  obtain ⟨w,t,q,b⟩ := frm.bottomEnd
  have xn : x.name = 0 := congrArg Cell.name a
  have xs : x.sign = false := congrArg Cell.sign a
  have wn : w.name = 0 := congrArg Cell.name b
  have ws : w.sign = false := congrArg Cell.sign b
  obtain ⟨y,m,ey⟩ := List.mem_map.mp (v.1.2.mem_iff.mp hi)
  have sy := frm.lower y m (ey ▸ n₂) (ey ▸ n₃)
  rw [q] at m
  have yt : y ∈ t := (List.mem_append.mp m).resolve_right (by
    simp only [List.mem_singleton]; intro e; subst y; exact n₀ (ey.symm.trans wn))
  obtain ⟨l₁,l₂,eq,_⟩ := List.eq_append_cons_of_mem yt
  rw [eq] at q
  refine ⟨x,y,w,l₁,l₂,l,Prod.ext p q,xn,xs,ey,sy,wn.trans xn.symm,ws.trans xs.symm,?_⟩
  obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hi
  rw [←p]
  exact (signAt_mem v.1.1 hc).trans (frm.upper c hc)

theorem normal_rotate (v : Proper s) (h : blank s = normal z u)
    (pos : ∀ x ∈ u, x.sign = false) (hi : i ∈ names s.1) (n₀ : i ≠ 0)
    (n₂ : i ≠ 2) (n₃ : i ≠ 3) :
    ∃ x y z : Cell, ∃ q r l : Row, s = (x::l,(q ++ y::r) ++ [z]) ∧
      x.name = 0 ∧ x.sign = false ∧ y.name = i ∧ y.sign = false ∧
      z.name = x.name ∧ z.sign = x.sign ∧ signAt (x::l) i = false :=
  (markerFrame_normal v h pos).rotate v hi n₀ n₂ n₃

end Qwe.Rauzy.Near
