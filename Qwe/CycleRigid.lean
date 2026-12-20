import Qwe.CycleRigidPins

/-! On a single alternating cycle the root determines every point by
successive matching steps. Consequently matching bare rows on a fixed
display already matches the full directed gap words. -/
namespace Qwe.Rauzy.Diagram

namespace Rigid
variable {F : Frame} {m n : Place} {s t : State} {u v : Row} {f : Point → Point}
    {b : Bool} {z : Point} {x y : Cell}

private theorem names_sign (h : blankCell x = blankCell y) :
    x.name = y.name ∧ x.sign = y.sign :=
  by simpa [blankCell] using h

private theorem finish (h : blankCell x = blankCell y)
    (pins : ∀ b, f (m x.name b) = n x.name b) :
    f (exit m x) = exit n y := by
  obtain ⟨a,b⟩ := names_sign h
  rw [exit,exit,pins,a,b]

private theorem begin_at (same : u.map blankCell = v.map blankCell) (fixed : f z = z)
    (pins : ∀ i ∈ names u, ∀ b, f (m i b) = n i b) :
    f (initial m z u) = initial n z v := by
  rw [← same_initial n z same]
  cases u with
  | nil => exact fixed
  | cons x xs => exact pins _ List.mem_cons_self _

theorem transfer (same : u.map blankCell = v.map blankCell) (fixed : f z = z)
    (pins : ∀ i ∈ names u, ∀ b, f (m i b) = n i b) :
    (endpoints (gaps m z u)).map (fun p => (f p.1,f p.2)) =
      endpoints (gaps n z v) := by
  induction u generalizing v with
  | nil => cases v <;> first | rfl | contradiction
  | cons x u ih =>
    cases v with
    | nil => contradiction
    | cons y v =>
      obtain ⟨a,h⟩ := List.cons.inj same
      have rest : ∀ i ∈ names u, ∀ b, f (m i b) = n i b :=
        fun i hi => pins i (List.mem_cons_of_mem _ hi)
      change (f (exit m x),f (initial m z u)) :: (f (initial m z u),f (exit m x)) ::
          (endpoints (gaps m z u)).map (fun p => (f p.1,f p.2)) =
        (exit n y,initial n z v) :: (initial n z v,exit n y) :: endpoints (gaps n z v)
      rw [finish a (pins _ List.mem_cons_self),begin_at h fixed rest,ih h rest]

private theorem fixed_edge {l : List Pair} {ps : List Point} {a b : Point}
    (perfect : Perfect ps l) (arc : (a,b) ∈ l) (lift : (f a,f b) ∈ l) :
    f a = a ↔ f b = b := by
  constructor
  · intro ea
    rw [ea] at lift
    exact (perfect.get lift).symm.trans (perfect.get arc)
  · intro eb
    rw [eb] at lift
    exact (perfect.get (perfect.paired lift).2).symm.trans (perfect.get (perfect.paired arc).2)

private theorem edge {a c : Point} {g : Signed.Row} (ar : (a,c,g) ∈ F.row b)
    (r : Regular F) (d : Displays F m s) (e : Displays F n t)
    (same : blank s = blank t) (v : Valid s) (fixed : f F.root = F.root)
    (pins : ∀ i ∈ names s.1, ∀ b, f (m i b) = n i b) :
    f a = a ↔ f c = c := by
  have sub : names (side s b) ⊆ names s.1 := by
    cases b
    · exact List.Subset.refl _
    · exact v.2.symm.subset
  have rows : (side s b).map blankCell = (side t b).map blankCell := by
    cases b
    · exact congrArg Prod.fst same
    · exact congrArg Prod.snd same
  have eq := transfer rows fixed (fun i hi => pins i (sub hi))
  have start : (a,c) ∈ endpoints (F.row b) :=
    List.mem_map_of_mem (f := fun x : Arc => (x.1,x.2.1)) ar
  apply fixed_edge (d.gap_perfect r b) start
  apply ((e.row b).map (fun x : Arc => (x.1,x.2.1))).mem_iff.mp
  change (f a,f c) ∈ endpoints (gaps n F.root (side t b))
  rw [← eq]
  exact List.mem_map_of_mem (f := fun p : Pair => (f p.1,f p.2))
    (((d.row b).map (fun x : Arc => (x.1,x.2.1))).mem_iff.mpr start)

theorem recover (r : Regular F) (same : u.map blankCell = v.map blankCell)
    (upper : gaps m F.root u ⊆ F.row b) (lower : gaps n F.root v ⊆ F.row b)
    (fixed : ∀ a ∈ F.points, f a = a)
    (pins : ∀ i ∈ names u, ∀ b, f (m i b) = n i b) : u = v := by
  induction u generalizing v with
  | nil => cases v <;> first | rfl | contradiction
  | cons x u ih =>
    cases v with
    | nil => contradiction
    | cons y v =>
      obtain ⟨h,j⟩ := List.cons.inj same
      have a : (exit m x,initial m F.root u,x.gap) ∈ F.row b := upper List.mem_cons_self
      have c : (exit n y,initial n F.root v,y.gap) ∈ F.row b := lower List.mem_cons_self
      have pt : exit m x ∈ F.points :=
        (r.row_support b).mem_iff.mp (List.mem_map_of_mem (f := Prod.fst) a)
      have eq := (finish h (pins _ List.mem_cons_self)).symm.trans (fixed _ pt)
      have lab : x.gap = y.gap := by
        rw [← get_label (r.row_nodup b) a,← get_label (r.row_nodup b) c,eq]
      have xy : x = y := by
        obtain ⟨l,k⟩ := names_sign h
        cases x; cases y; simp_all only
      exact congr (congrArg List.cons xy) (ih j (fun _ m => upper (List.mem_append_right _ m))
        (fun _ m => lower (List.mem_append_right _ m))
        (fun i hi => pins i (List.mem_cons_of_mem _ hi)))

theorem unique (r : Regular F)
    (conn : ∀ x y, x ∈ F.points → y ∈ F.points → Marked.Connected F x y)
    (v : Proper s) (d : Displays F m s) (e : Displays F n t) (same : blank s = blank t) :
    s = t := by
  obtain ⟨root,f,fix,pins⟩ := points d e r v same
  have propagate {a c : Point} (h : Marked.Connected F a c) : f a = a ↔ f c = c := by
    induction h with
    | self => exact Iff.rfl
    | edge h =>
      rcases List.mem_append.mp h with top | bot
      · exact edge (b := false) top r d e same v.1 fix pins
      · exact edge (b := true) bot r d e same v.1 fix pins
    | symm _ ih => exact ih.symm
    | trans _ _ ih jh => exact ih.trans jh
  have fixed (a : Point) (ma : a ∈ F.points) : f a = a :=
    (propagate (conn _ _ root ma)).mp fix
  exact Prod.ext
    (recover (b := false) r (congrArg Prod.fst same) d.top.subset e.top.subset fixed pins)
    (recover (b := true) r (congrArg Prod.snd same) d.bottom.subset e.bottom.subset fixed
      (fun i hi => pins i (v.1.2.mem_iff.mpr hi)))

end Rigid

theorem cycle_rigid {F : Frame} {m n : Place} {s t : State} (r : Regular F)
    (conn : ∀ x y, x ∈ F.points → y ∈ F.points → Marked.Connected F x y)
    (p : Proper s) (_q : Proper t) (h : Displays F m s) (k : Displays F n t)
    (bare : Bare s t) : Equivalent s t := by
  obtain ⟨f,b,inj,sur,eq⟩ := Equivalent.symm bare
  have ren : Equivalent t (rename f b t) := ⟨f,b,inj,sur,rfl⟩
  obtain ⟨u,display⟩ := k.equivalent ren
  have same : blank s = blank (rename f b t) := by
    rw [←eq]
    simp [blank,rename,List.map_map,blankCell,paint,Function.comp_def]
  rw [Rigid.unique r conn p h display same]
  exact ren.symm

end Qwe.Rauzy.Diagram
