import Qwe.PaperCycleRead

/-! For every choice of retained names including both heads, compare
the cycles of the smaller state with the cycles of the original one.
Each projected cycle lies in one block of the partition obtained
by successively identifying the two ends of each deleted pair. -/
namespace Qwe.Rauzy.Seven.Deletion
open Diagram Marked
variable {F G : Frame} {m n : Place} {s t : State} {k : Nat → Bool} {f : Point → Point}

theorem list_hidden (v : Proper s) (eq : blank (restrictTo k s) = blank t) :
    ∃ js : List Nat, js.Nodup ∧ (∀ i, i ∈ js ↔ Hidden s t i) ∧
      t.1.length + js.length = s.1.length := by
  have rem := names_kept eq
  refine ⟨(names s.1).filter (fun i => !(k i)),v.1.1.filter _,?_,?_⟩
  · intro i
    rw [Hidden,rem,List.mem_filter,List.mem_filter]
    cases k i <;> simp
  have eq := (List.filter_append_perm k (names s.1)).length_eq
  rw [List.length_append,←rem] at eq
  simpa only [names,List.length_map] using eq

/-- The projected cycles surject onto the blocks, since the original
points all occur on expanded gaps. No new identifications are possible
between distinct blocks when reconnecting the two matchings. -/
theorem projected_blocks (h : Lifts s t F G m n f) :
    (blocks F m (Hidden s t)).length ≤ (classes G).length := by
  classical
  apply compare (fun p q => ∃ z, Joined F m (Hidden s t) (f z) = p ∧ Connected G z = q)
    (distinct _ _ _)
  · intro p hp
    obtain ⟨x,hx,rfl⟩ := block_mem.mp hp
    obtain ⟨z,hz,path⟩ := h.cover x hx
    exact ⟨_,classes_mem z hz,z,same_block.mpr path.symm,rfl⟩
  · rintro p _ p' _ q ⟨x,rfl,rfl⟩ ⟨y,rfl,eq⟩
    exact same_block.mpr (h.send ((same_class _ _).mp eq).symm)

/-- The number of blocks drops at most once per contracted pair. -/
theorem count_lift (v : Proper s) (a : Displays F m s) (r : Regular F)
    (eq : blank (restrictTo k s) = blank t) :
    (classes F).length + t.1.length ≤ (blocks F m (Hidden s t)).length + s.1.length := by
  obtain ⟨js,_,mem,len⟩ := list_hidden v eq
  have pts (i) (hi : i ∈ js) (b) : m i b ∈ F.points :=
    Inversion.pin_points a r v i ((mem i).mp hi).1 b
  have le := count js pts
  unfold parts at le
  rw [show (fun j => j ∈ js) = Hidden s t from funext fun j => propext (mem j)] at le
  omega

/-- When the bound is tight the surjection of projected cycles onto
blocks is a bijection. -/
theorem reflect (v : Proper s) (a : Displays F m s) (r : Regular F)
    (eq : blank (restrictTo k s) = blank t) (h : Lifts s t F G m n f)
    (tight : (classes F).length + t.1.length = (classes G).length + s.1.length)
    {x y : Point} (hx : x ∈ G.points) (hy : y ∈ G.points)
    (path : Joined F m (Hidden s t) (f x) (f y)) : Connected G x y := by
  classical
  apply Classical.byContradiction
  intro no
  have less : (blocks F m (Hidden s t)).length ≤ ((classes G).erase (Connected G x)).length := by
    apply compare (fun p q => ∃ z, Joined F m (Hidden s t) (f z) = p ∧ Connected G z = q)
      (distinct _ _ _)
    · intro p hp
      obtain ⟨u,hu,rfl⟩ := block_mem.mp hp
      obtain ⟨z,hz,c⟩ := h.cover u hu
      by_cases e : Connected G z = Connected G x
      · have ne : Connected G y ≠ Connected G x := fun e => no ((same_class x y).mp e.symm)
        have same := c.trans ((h.send ((same_class _ _).mp e)).trans path)
        exact ⟨_,(List.mem_erase_of_ne ne).mpr (classes_mem y hy),y,same_block.mpr same.symm,rfl⟩
      exact ⟨_,(List.mem_erase_of_ne e).mpr (classes_mem z hz),z,same_block.mpr c.symm,rfl⟩
    · rintro p _ p' _ q ⟨u,rfl,rfl⟩ ⟨z,rfl,e⟩
      exact same_block.mpr (h.send ((same_class _ _).mp e).symm)
  have le := count_lift v a r eq
  rw [List.length_erase_of_mem (classes_mem x hx)] at less
  have := List.length_pos_of_mem (classes_mem x hx)
  omega

theorem cycle_bound (v : Proper s) (w : Proper t) (ht : Plus.Ready k s.1)
    (hb : Plus.Ready k s.2) (eq : blank (restrictTo k s) = blank t) :
    cycles s + t.1.length ≤ cycles t + s.1.length := by
  obtain ⟨r,_,m,a⟩ := frame_ok v.1 v.2.1
  obtain ⟨q,_,n,b⟩ := frame_ok w.1 w.2.1
  obtain ⟨_,h⟩ := lift v w ht hb eq a b q
  exact Nat.le_trans (count_lift v a r eq) (Nat.add_le_add (projected_blocks h) (Nat.le_refl _))

theorem mu_mono (v : Proper s) (w : Proper t) (ht : Plus.Ready k s.1)
    (hb : Plus.Ready k s.2) (eq : blank (restrictTo k s) = blank t) :
    mu t ≤ mu s := by
  have := cycle_bound v w ht hb eq
  rw [mu_eq v.1 v.2.1,mu_eq w.1 w.2.1]
  omega

theorem project_mono (p : Projects s t) (v : Proper s) (w : Proper t) :
    mu t ≤ mu s := by
  obtain ⟨_,_,a,b,h⟩ := p
  exact mu_mono v w a b h.blank_restrict

theorem expand_mono {D : Expansion} (v : Proper s) (w : Proper (expandState D s)) :
    mu s ≤ mu (expandState D s) := by
  let k := fun i => decide (i ∈ names s.1)
  have ready (b : Bool) : Plus.Ready k (expandRow D (side s b)) := by
    obtain ⟨x,_,u,_,hx,_,_⟩ := Trace.opposed v.2.1 b
    have sub : names (side s b) ⊆ names s.1 := by
      cases b
      · exact List.Subset.refl _
      exact v.1.2.symm.subset
    have mx : x.name ∈ names s.1 := sub
      (by rw [hx]; exact List.mem_cons_self)
    rw [hx]
    exact ⟨_,_,rfl,decide_eq_true mx⟩
  exact mu_mono w v (ready false) (ready true) (blank_retain D v.1 w.1)

end Qwe.Rauzy.Seven.Deletion
