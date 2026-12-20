import Qwe.PaperReturnDelete
import Qwe.ChainsRemove
import Qwe.NearDrop

/-! A single parallel-edge insertion. In the two matching lists an
adjacency adds exactly the same two fresh points, connected only to
each other. All old alternating cycles remain distinct. -/
namespace Qwe.Rauzy.Return.Paper
open Diagram Marked Chains.Merge
variable {F : Frame} {a b : Point} {g h : Signed.Row}

private theorem old_points (reg : Regular (extend F a b g h)) {x : Point} (m : x ∈ F.points) :
    x ≠ a ∧ x ≠ b := by
  have d : (a::b::F.points).Nodup := reg.top
  rw [List.nodup_cons,List.nodup_cons] at d
  exact ⟨fun e => d.1 (List.mem_cons_of_mem _ (e ▸ m)),fun e => d.2.1 (e ▸ m)⟩

private theorem source {x y : Point} {w : Signed.Row} (reg : Regular F)
    (hit : (x,y,w) ∈ F.top ++ F.bottom) : x ∈ F.points := by
  rcases List.mem_append.mp hit with l|r
  · exact List.mem_map_of_mem (f := Prod.fst) l
  · exact reg.shared.mem_iff.mpr (List.mem_map_of_mem (f := Prod.fst) r)

private theorem reverse_arc {x y : Point} {w : Signed.Row}
    (d : ∃ m s, Displays F m s) (hit : (x,y,w) ∈ F.top ++ F.bottom) :
    (y,x,Signed.bar w) ∈ F.top ++ F.bottom := by
  obtain ⟨m,s,di⟩ := d
  rcases List.mem_append.mp hit with l|r
  · exact List.mem_append_left _ (di.reverse (b := false) l)
  · exact List.mem_append_right _ (di.reverse (b := true) r)

private theorem reflect (d : ∃ m s, Displays F m s) (reg : Regular (extend F a b g h))
    {x y : Point} (c : Connected (extend F a b g h) x y) :
    (x ∈ F.points ↔ y ∈ F.points) ∧ (x ∈ F.points → Connected F x y) := by
  induction c with
  | self => exact ⟨Iff.rfl,fun _ => .self _⟩
  | symm _ ih => exact ⟨ih.1.symm,fun m => (ih.2 (ih.1.mpr m)).symm⟩
  | trans _ _ l r => exact ⟨l.1.trans r.1,fun m => (l.2 m).trans (r.2 (l.1.mp m))⟩
  | @edge i j u hit =>
    by_cases fresh : (i,j) = (a,b) ∨ (i,j) = (b,a)
    · have na : a ∉ F.points := fun m => (old_points reg m).1 rfl
      have nb : b ∉ F.points := fun m => (old_points reg m).2 rfl
      rcases fresh with e|e <;> obtain ⟨rfl,rfl⟩ := Prod.mk.inj e <;> simp_all only
        [iff_self,false_implies,and_self]
    have old : (i,j,u) ∈ F.top ++ F.bottom := by
      simp only [extend,List.mem_append,both,List.mem_cons,List.not_mem_nil,Prod.mk.injEq] at hit
      simp only [Prod.mk.injEq] at fresh
      rw [List.mem_append]
      grind
    have first := source (regular reg) old
    have second := source (regular reg) (reverse_arc d old)
    exact ⟨iff_of_true first second,fun _ => .edge old⟩

private theorem new_cycle (d : ∃ m s, Displays F m s)
    (reg : Regular (extend F a b g h)) :
    (classes F).length + 1 ≤ (classes (extend F a b g h)).length := by
  classical
  let G := extend F a b g h
  let point := fun C => Classical.epsilon fun p => p ∈ F.points ∧ Connected F p = C
  have ok {C} (m : C ∈ classes F) : point C ∈ F.points ∧ Connected F (point C) = C :=
    Classical.epsilon_spec (List.mem_map.mp (List.mem_eraseDups.mp m))
  let image := fun C => Connected G (point C)
  have nd : ((classes F).map image).Nodup := by
    apply List.pairwise_map.mpr
    apply List.Pairwise.imp_of_mem _ (Seven.classes_nodup F)
    intro i j hi hj ne eq
    have e := (reflect d reg ((same_class _ _).mp eq)).2 (ok hi).1
    exact ne ((ok hi).2.symm.trans (((same_class _ _).mpr e).trans (ok hj).2))
  have fresh : Connected G a ∉ (classes F).map image := by
    intro m
    obtain ⟨C,mc,e⟩ := List.mem_map.mp m
    have ha := (reflect d reg ((same_class _ _).mp e)).1.mp (ok mc).1
    exact (old_points reg ha).1 rfl
  have sub : Connected G a :: (classes F).map image ⊆ classes G := by
    intro C m
    rcases List.mem_cons.mp m with rfl|rest
    · exact classes_mem _ List.mem_cons_self
    obtain ⟨D,md,rfl⟩ := List.mem_map.mp rest
    exact classes_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (ok md).1))
  have bound := (List.nodup_cons.mpr ⟨fresh,nd⟩).length_le_of_subset sub
  simpa only [List.length_cons,List.length_map] using bound

variable {x y : Cell} {u v p q : Row} {k : Signed.Row} {z : Bool}

theorem add_parallel (big : Proper (Near.split x y u v p q z h k))
    (small : Proper (fold y u v p q z k)) :
    cycles (fold y u v p q z k) + 1 ≤ cycles (Near.split x y u v p q z h k) := by
  let s := Near.split x y u v p q z h k
  let t := fold y u v p q z k
  obtain ⟨r,_,m,showS⟩ := frame_ok big.1 big.2.1
  let n := fuse m x y
  let F : Frame := ⟨(frame s).root,gaps n (frame s).root t.1,gaps n (frame s).root t.2⟩
  let G := extend F (exit m x) (entry m y) x.gap h
  obtain ⟨l,w,top,bot⟩ := unjoin (m := m) x y (frame s).root big.1
  have showT : Displays F n t := ⟨l.symm.trans (showS.meet.trans w),.refl _,.refl _⟩
  have larger : Displays G m s := ⟨showS.meet,top,bot⟩
  have good : Regular G := by
    have tt := (showS.top.symm.trans larger.top).map Prod.fst
    have bb := (showS.bottom.symm.trans larger.bottom).map Prod.fst
    exact ⟨tt.nodup r.top,bb.nodup r.bottom,tt.symm.trans (r.shared.trans bb)⟩
  rw [Seven.count_classes small showT (regular good),Seven.count_classes big larger good]
  exact new_cycle ⟨_,_,showT⟩ good

end Qwe.Rauzy.Return.Paper
