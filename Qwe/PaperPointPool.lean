import Qwe.PaperCliqueRank
import Qwe.NearComponents

/-! §14.4. Fix the root and, when Z occurs, the common start.
An image of a single point on the remaining cycle determines the
entire placement. The chosen point depends only on the fixed frame
and fixed start, never on the image placement. -/
namespace Qwe.Rauzy.Near
open Diagram Marked
variable {F : Frame} {s : State} {m : Place} {z : Bool} {u : Row} {p : Point}

theorem one_free_cycle (r : Regular F) (v : Proper s) (d : Displays F m s)
    (e : blank s = normal z u) (fixed : z = true → initial m F.root s.1 = p) :
    ∃ x ∈ F.points, ∀ y ∈ F.points, Connected F F.root y ∨
      (z = true ∧ Connected F p y) ∨ Connected F x y := by
  have bound : (classes F).length ≤ 2 + z.toNat := by
    rw [←Seven.count_classes v d r]
    exact PaperChord.grouped_cycles v (e.trans (groups_normal _ _).symm)
  have rt : F.root ∈ F.points := by
    have ne : s.1 ≠ [] := by
      have rows := congrArg Prod.fst e
      intro empty; simp [blank,empty,normal] at rows
    exact ((auxiliary_support m F.root ne).trans (d.top.map Prod.fst)).mem_iff.mp
      List.mem_cons_self
  by_cases left : ∃ x ∈ F.points, ¬ Connected F F.root x ∧
      ¬ (z = true ∧ Connected F p x)
  case neg =>
    refine ⟨F.root,rt,fun y my => ?_⟩
    by_cases a : Connected F F.root y
    · exact .inl a
    exact .inr (.inl (Classical.byContradiction fun b => left ⟨y,my,a,b⟩))
  obtain ⟨x,mx,ox,fx⟩ := left
  refine ⟨x,mx,fun y my => ?_⟩
  by_cases a : Connected F F.root y
  · exact .inl a
  by_cases b : z = true ∧ Connected F p y
  · exact .inr (.inl b)
  refine .inr (.inr (Classical.byContradiction fun c => ?_))
  have R := classes_mem _ rt
  have X := classes_mem _ mx
  have Y := classes_mem _ my
  cases z
  · have nd : [Connected F F.root,Connected F x,Connected F y].Nodup := by
      simp [same_class,ox,a,c]
    have le := nd.length_le_of_subset (l₂ := classes F) (by
      intro l h; rcases List.mem_cons.mp h with rfl|h
      · exact R
      rcases List.mem_cons.mp h with rfl|h
      · exact X
      simpa using List.mem_singleton.mp h ▸ Y)
    simp at le bound; omega
  · have f := normal_free e d r
    have mp : p ∈ F.points := (fixed rfl) ▸ f.1
    have op : ¬ Connected F F.root p := (fixed rfl) ▸ f.2.2.2.1
    have P := classes_mem _ mp
    have nd : [Connected F F.root,Connected F p,Connected F x,Connected F y].Nodup := by
      simp only [true_and] at fx b
      simp [same_class,ox,a,c,op,fx,b]
    have le := nd.length_le_of_subset (l₂ := classes F) (by
      intro l h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h
      rcases h with rfl|rfl|rfl|rfl <;> assumption)
    simp at le bound; omega

/-- Fix one model as a source. Two alignments from it with the same
image of the chosen point give the same state. -/
theorem cycle_pool (r : Regular F) (z : Bool) (u : Row) (p : Point) :
    ∃ pool : List State, pool.length = F.points.length ∧
      ∀ s, Model F z u p s → s ∈ pool := by
  classical
  by_cases ex : ∃ s, Model F z u p s
  case neg =>
    exact ⟨List.replicate F.points.length ([],[]),by simp,
      fun s hs => False.elim (ex ⟨s,hs⟩)⟩
  obtain ⟨s,v,e,m,d,fixed⟩ := ex
  obtain ⟨x,mx,cover⟩ := one_free_cycle r v d e fixed
  let hit := fun y t => Proper t ∧ ∃ n f, Align F s m t n f ∧
    (z = true → initial n F.root t.1 = p) ∧ f x = y
  let pick := fun y => if h : ∃ t, hit y t then Classical.choose h else ([],[])
  refine ⟨F.points.map pick,List.length_map _,?_⟩
  rintro t ⟨vt,et,n,dt,start⟩
  obtain ⟨f,h⟩ := align d r v dt (e.trans et.symm)
  have witness : ∃ w, hit (f x) w := ⟨t,vt,n,f,h,start,rfl⟩
  have get : hit (f x) (pick (f x)) := by
    simp only [pick,dite_eq_left witness]; exact Classical.choose_spec witness
  obtain ⟨vw,l,g,j,other,equal⟩ := get
  refine List.mem_map.mpr ⟨_,h.image d v r mx,j.equal h vw r ?_ d v⟩
  intro y my
  rcases cover y my with root|⟨hz,path⟩|path
  · exact (j.propagate h d v r root).mp (j.root.trans h.root.symm)
  · apply (j.propagate h d v r path).mp
    rw [←fixed hz,j.start,h.start,other hz,start hz]
  exact (j.propagate h d v r path).mp equal

theorem cycle_both (r : Regular F) (word : Bool → Row) (p : Point) :
    ∃ pool : List State, pool.length = 2 * F.points.length ∧
      ∀ z s, Model F z (word z) p s → s ∈ pool := by
  obtain ⟨u,h,a⟩ := cycle_pool r false (word false) p
  obtain ⟨v,l,b⟩ := cycle_pool r true (word true) p
  refine ⟨u ++ v,by rw [List.length_append,h,l]; omega,?_⟩
  rintro (_|_) s m
  · exact List.mem_append_left _ (a s m)
  exact List.mem_append_right _ (b s m)

end Qwe.Rauzy.Near
