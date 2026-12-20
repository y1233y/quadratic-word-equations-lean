import Qwe.NearFrameRank
import Qwe.NearContraction

/-! On deleting a parallel pair, two points and exactly one
alternating component disappear. Iterate before using the clique rule. -/
namespace Qwe.Rauzy.Near.Inverse
open Diagram Marked Chains Chains.Merge Chains.Distribution
variable {F : Frame} {a b : Point} {g h : Signed.Row}
  {M : Kit} {L : List Nat} {s : State} {m : Place}

def Supported (F : Frame) := ∀ {x y : Point} {g}, (x,y,g) ∈ F.top ++ F.bottom →
  x ∈ F.points ∧ y ∈ F.points

theorem supported (d : Displays F m s) (r : Regular F) : Supported F := by
  intro x y g e
  have both (b : Bool) (mem : (x,y,g) ∈ F.row b) : x ∈ F.points ∧ y ∈ F.points := by
    have ok := d.gap_perfect r b
    have edge : (x,y) ∈ endpoints (F.row b) := List.mem_map.mpr ⟨_,mem,rfl⟩
    exact ⟨ok.support.mem_iff.mp (List.mem_map_of_mem edge),
      ok.support.mem_iff.mp (List.mem_map_of_mem (ok.paired edge).2)⟩
  exact (List.mem_append.mp e).elim (both false) (both true)

private theorem split_edge {x y : Point} {k}
    (e : (x,y,k) ∈ (extend F a b g h).top ++ (extend F a b g h).bottom) :
    (x = a ∧ y = b) ∨ (x = b ∧ y = a) ∨ (x,y,k) ∈ F.top ++ F.bottom := by
  simp only [extend,both,List.mem_append,List.mem_cons,List.not_mem_nil,Prod.mk.injEq] at e ⊢
  grind

private theorem add_supported (p : Supported F) : Supported (extend F a b g h) := by
  intro x y k e
  change x ∈ a :: b :: F.points ∧ y ∈ a :: b :: F.points
  rcases split_edge e with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|old
  · simp
  · simp
  simp [(p old).1,(p old).2]

theorem add_class (p : Supported F) (r : Regular (extend F a b g h)) :
    (classes (extend F a b g h)).length = (classes F).length + 1 := by
  classical
  let G := extend F a b g h
  have nd : (a :: b :: F.points).Nodup := r.top
  simp only [List.nodup_cons,List.mem_cons,not_or] at nd
  have outside (x : Point) (m : x ∈ F.points) : x ≠ a ∧ x ≠ b := by grind
  have split {x y : Point} (e : Connected G x y) :
      Connected F x y ∨ ((x = a ∨ x = b) ∧ (y = a ∨ y = b)) := by
    induction e with
    | self => exact .inl (.self _)
    | edge e =>
      rcases split_edge e with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|old
      · exact .inr (by simp)
      · exact .inr (by simp)
      exact .inl (.edge old)
    | symm _ ih => exact ih.elim (fun q => .inl q.symm) (fun q => .inr q.symm)
    | @trans x y z _ _ u w =>
      have fixed {x y : Point} (q : Connected F x y) : x = y ∨ x ∈ F.points ∧ y ∈ F.points := by
        induction q with
        | self => exact .inl rfl
        | edge e => exact .inr (p e)
        | symm _ ih => grind
        | trans _ _ i j => grind
      rcases u with u|u <;> rcases w with w|w
      · exact .inl (u.trans w)
      · have := fixed u; grind
      · have := fixed w; grind
      exact .inr ⟨u.1,w.2⟩
  have keep {x y : Point} (e : Connected F x y) : Connected G x y := by
    induction e with
    | self => exact .self _
    | @edge _ _ k e =>
      apply Connected.edge (g := k)
      rcases List.mem_append.mp e with t|t
      · exact List.mem_append_left _ (List.mem_append_right _ t)
      · exact List.mem_append_right _ (List.mem_append_right _ t)
    | symm _ h => exact .symm h
    | trans _ _ i j => exact .trans i j
  have old (x : Point) (hx : x ∈ F.points) : Connected G x = Connected F x :=
    funext fun y => propext ⟨fun e => (split e).resolve_right (by have := outside x hx; grind),keep⟩
  have same : Connected G a = Connected G b :=
    (same_class _ _).mpr (.edge (g := g) (List.mem_append_left _ List.mem_cons_self))
  have fresh : Connected G a ∉ classes F := by
    intro hit
    obtain ⟨x,hx,e⟩ := List.mem_map.mp (List.mem_eraseDups.mp hit)
    have f := (same_class _ _).mp ((old x hx).trans e)
    have := split f
    have ne := outside x hx
    have no : ¬Connected F x a := by
      intro q
      have fixed {i j} (q : Connected F i j) : i = j ∨ i ∈ F.points ∧ j ∈ F.points := by
        induction q with
        | self => exact .inl rfl
        | edge t => exact .inr (p t)
        | symm _ ih => grind
        | trans _ _ u w => grind
      have := fixed q
      grind
    grind
  have eq : (classes G).Perm (Connected G a :: classes F) := by
    apply (List.perm_ext_iff_of_nodup (Seven.classes_nodup _) (List.nodup_cons.mpr
      ⟨fresh,Seven.classes_nodup _⟩)).mpr
    intro z
    have sameMap : F.points.map (Connected G) = F.points.map (Connected F) :=
      List.map_congr_left old
    have pts : G.points = a :: b :: F.points := rfl
    simp [classes,pts,sameMap,←same]
  exact eq.length_eq

theorem insert_rank (d : Displays F m s) (reg : Regular (M.insert F L)) :
    (M.insert F L).points.length / 2 - (classes (M.insert F L)).length =
      F.points.length / 2 - (classes F).length := by
  have start : Supported F := supported d (core_regular reg)
  suffices Supported (M.insert F L) ∧
      (M.insert F L).points.length / 2 - (classes (M.insert F L)).length =
        F.points.length / 2 - (classes F).length from this.2
  induction L with
  | nil => exact ⟨start,rfl⟩
  | cons i L ih =>
    let G := M.insert F L
    let H := extend G (M.pin i false) (M.pin i true) (M.top i) (M.bottom i)
    have r : Regular H := reg
    obtain ⟨sup,eq⟩ := ih (Merge.regular r)
    have extra : (classes H).length = (classes G).length + 1 := add_class sup r
    have pts : H.points.length = G.points.length + 2 := rfl
    change Supported H ∧ H.points.length / 2 - (classes H).length = _
    refine ⟨add_supported sup,?_⟩
    rw [pts,extra,←eq]
    unfold G
    omega

end Qwe.Rauzy.Near.Inverse
