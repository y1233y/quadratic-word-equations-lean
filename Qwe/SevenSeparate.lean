import Qwe.SevenTree

/-! §9.5. Distinguish two projected cycles by opening a separating
edge of the hidden tree. -/
namespace Qwe.Rauzy.Seven
open Diagram Inversion Marked
variable {s t u : State} {F G : Frame} {m n : Place} {i j : Nat} {b a : Bool}

theorem project_apart (p : Projects s u) (v : Proper s) (w : Proper u)
    (d : Displays F m s) (e : Displays G n u) (r : Regular G)
    (hi : i ∈ names u.1) (hj : j ∈ names u.1)
    (diff : ¬ Joined F m (Hidden s u) (m i a) (m j b)) :
    ¬ Connected G (n i a) (n j b) := by
  obtain ⟨_,_,ht,hb,model⟩ := p
  obtain ⟨_,h⟩ := Deletion.lift v w ht hb model.blank_restrict d e r
  intro path
  have z := h.send path
  rw [h.pins _ hi,h.pins _ hj] at z
  exact diff z

/-- At μ = 6 the projected cycles are exactly the components obtained
by adjoining the deleted pairs. The two projections keep the same seven
names, possibly with different auxiliary labels. -/
theorem component_iff {w : State} (v : Proper s) (d : Displays F m s) (r : Regular F)
    (_p : Projects s t) (_q : Q t) (six : mu s = 6) (pr : Projects s u) (vu : Proper u)
    (e : Displays G n u) (reg : Regular G) (pw : Projects u w) (qw : Q w)
    (_perm : (names w.1).Perm (names t.1))
    (hi : i ∈ names u.1) (hj : j ∈ names u.1) :
    Connected G (n i a) (n j b) ↔ Joined F m (Hidden s u) (m i a) (m j b) := by
  have mark : seven u := ⟨w,w,w,[],[],pw,qw.2.1,.nil _,qw,.nil _,Equivalent.refl _⟩
  have eq := (pr.tree v vu six mark).2
  obtain ⟨k,_,ht,hb,model⟩ := pr
  obtain ⟨_,h⟩ := Deletion.lift v vu ht hb model.blank_restrict d e reg
  have le := List.length_filter_le k (names s.1)
  rw [←model.left] at le
  simp only [names,List.length_map] at le
  rw [count_classes v d r,count_classes vu e reg] at eq
  constructor
  · intro conn
    have z := h.send conn
    rw [h.pins _ hi,h.pins _ hj] at z
    exact z
  intro path
  apply Deletion.reflect v d r model.blank_restrict h (by omega)
    (pin_points e reg vu i hi a) (pin_points e reg vu j hj b)
  rwa [h.pins _ hi,h.pins _ hj]

theorem choose_opening (v : Proper s) (d : Displays F m s) (r : Regular F)
    (clear : Promote.Clear s) (p : Projects s t) (q : Q t) (six : mu s = 6)
    (hi : i ∈ names t.1) (hj : j ∈ names t.1) (diff : ¬ Connected F (m i a) (m j b)) :
    ∃ e u, Hidden s t e ∧ Projects s u ∧ Proper u ∧ ClearBase u ∧
      (names u.1).Perm (e :: names t.1) ∧ u.1.length = 8 ∧ cycles u = 2 ∧
      ∀ {G n}, Displays G n u → Regular G → ¬ Connected G (n i a) (n j b) := by
  have inside := p.embedding v q.1
  obtain ⟨e,h,sep⟩ := separating_pair v d r p q six
    (pin_points d r v i (inside.mem hi) a) (pin_points d r v j (inside.mem hj) b) diff
  obtain ⟨u,pr,w,cb,perm,len,_,two⟩ := open_hidden v clear p q h.1 h.2
  have eq : Hidden s u = fun k => Hidden s t k ∧ k ≠ e := by
    funext k
    apply propext
    simp only [Hidden,perm.mem_iff,List.mem_cons,not_or]
    exact ⟨fun z => ⟨⟨z.1,z.2.2⟩,z.2.1⟩,fun z => ⟨z.1.1,z.2,z.1.2⟩⟩
  refine ⟨e,u,h,pr,w,cb,perm,len,two six,?_⟩
  intro G n disp reg
  apply project_apart pr v w d disp reg (perm.mem_iff.mpr (List.mem_cons_of_mem _ hi))
    (perm.mem_iff.mpr (List.mem_cons_of_mem _ hj))
  rwa [eq]

end Qwe.Rauzy.Seven
