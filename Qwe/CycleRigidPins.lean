import Qwe.Marked
import Qwe.RootAux

/-! A change of placement induces a map on points fixing the root.
The two initial pins are identified in both placements. Every other
pin and the root occur exactly once in the first matching. -/
namespace Qwe.Rauzy.Diagram.Rigid

variable {F : Frame} {m n : Place} {s t : State} {u v : Row} {x y : Cell}

private theorem assign {l : List Pin} {a : Pin → Point} (b : Pin → Point)
    {z : Point} (nd : (l.map a ++ [z]).Nodup) :
    ∃ f : Point → Point, f z = z ∧ ∀ w ∈ l, f (a w) = b w := by
  induction l with
  | nil => exact ⟨id,rfl,by simp⟩
  | cons w l ih =>
    obtain ⟨no,rest⟩ := List.nodup_cons.mp nd
    obtain ⟨f,fix,ok⟩ := ih rest
    have ne : z ≠ a w := fun e => no (List.mem_append_right _ (List.mem_singleton.mpr e.symm))
    refine ⟨fun i => if i = a w then b w else f i,by simp [ne,fix],?_⟩
    intro q h
    rcases List.mem_cons.mp h with rfl|hit
    · simp
    · exact (ite_eq_right (fun e => no (List.mem_append_left _ (List.mem_map.mpr ⟨q,hit,e⟩)))).trans
        (ok _ hit)

private theorem pin_mem {i : Nat} (mem : i ∈ names u) (b : Bool) : (i,b) ∈ pins u := by
  obtain ⟨w,hw,rfl⟩ := List.mem_map.mp mem
  refine List.mem_flatMap.mpr ⟨w,hw,?_⟩
  cases w.sign <;> cases b <;> simp

private theorem ordered (d : Displays F m (x::u,y::v)) (r : Regular F)
    (valid : Valid (x::u,y::v)) (ne : x.name ≠ y.name) (meet : entry n x = entry n y) :
    F.root ∈ F.points ∧ ∃ f : Point → Point, f F.root = F.root ∧
      ∀ i ∈ names (x::u), ∀ b, f (m i b) = n i b := by
  let l := (x.name,!x.sign) :: pins u
  let onPin := fun (a : Place) (w : Pin) => a w.1 w.2
  have eq : l.map (onPin m) ++ [F.root] = (gaps m F.root (x::u)).map Prod.fst :=
    (List.cons.inj (sources m F.root (x::u))).2
  have nd : (l.map (onPin m) ++ [F.root]).Nodup := by
    rw [eq]
    exact (d.top.map Prod.fst).symm.nodup r.top
  have root : F.root ∈ F.points :=
    (d.top.map Prod.fst).mem_iff.mp (by rw [←eq]; simp)
  obtain ⟨f,fix,ok⟩ := assign (onPin n) nd
  have hy : (y.name,y.sign) ∈ l := by
    have m' : y.name ∈ names (x::u) := valid.2.mem_iff.mpr List.mem_cons_self
    exact (List.mem_cons.mp (pin_mem m' y.sign)).resolve_left (by simp [ne.symm])
  have match_start : f (entry m x) = entry n x := by
    have hm : entry m x = entry m y := d.meet
    rw [hm,meet]
    exact ok _ hy
  refine ⟨root,f,fix,?_⟩
  intro i hi b
  rcases List.mem_cons.mp (pin_mem hi b) with h|h
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
    exact match_start
  · exact ok _ h

theorem same_initial (n : Place) (z : Point)
    (h : u.map blankCell = v.map blankCell) : initial n z u = initial n z v := by
  have eq (w : Row) : initial n z (w.map blankCell) = initial n z w := by cases w <;> rfl
  rw [←eq u,←eq v,h]

theorem points_valid (d : Displays F m s) (e : Displays F n t) (r : Regular F) (v : Valid s) (distinct : Distinct s)
    (same : blank s = blank t) :
    F.root ∈ F.points ∧ ∃ f : Point → Point, f F.root = F.root ∧
      ∀ i ∈ names s.1, ∀ b, f (m i b) = n i b := by
  have meet : initial n F.root s.1 = initial n F.root s.2 :=
    (same_initial n F.root (congrArg Prod.fst same)).trans
      (e.meet.trans (same_initial n F.root (congrArg Prod.snd same)).symm)
  obtain ⟨x,y,u,w,a,b,ne⟩ := Trace.opposed distinct false
  rcases s with ⟨left,right⟩
  change left = _ at a
  change right = _ at b
  subst left right
  exact ordered d r v ne meet

theorem points (d : Displays F m s) (e : Displays F n t) (r : Regular F) (v : Proper s)
    (same : blank s = blank t) :
    F.root ∈ F.points ∧ ∃ f : Point → Point, f F.root = F.root ∧
      ∀ i ∈ names s.1, ∀ b, f (m i b) = n i b :=
  points_valid d e r v.1 v.2.1 same

end Qwe.Rauzy.Diagram.Rigid
