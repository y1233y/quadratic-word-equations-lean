import Qwe.PaperDiagramCount
import Qwe.SevenOpen

/-! Gap labels do not enter the predicates Q and ClearBase. The same is true
after a projection deleting one prescribed variable. This allows two sides
of a common deletion to be relabelled by their new shared gap indices. -/
namespace Qwe.Rauzy
open Promote Select Inversion
variable {s t u w : State} {i : Nat}

theorem Bare.proper (h : Bare s t) (v : Proper s) : Proper t :=
  ⟨h.valid v.1,h.distinct v.2.1,h.irred v.2.2⟩

theorem Bare.of_blank (h : blank s = blank t) : Bare s t := by
  rw [Bare,h]
  exact Equivalent.refl _

theorem Marked.Q.of_bare (h : Bare s t) (q : Marked.Q s) : Marked.Q t := by
  have v := h.proper q.1
  obtain ⟨f,num⟩ := Numbering.of_bare q.1.1 h
  have len : t.1.length = 7 := by simpa [names,q.2.1] using congrArg List.length num.top
  have one := (Seven.bare_cycles q.1 v h).symm.trans q.2.2.1
  have base := (Emb.numbered num q.1).base q.1 (Seven.base_of_Q q)
  exact ⟨v,len,one,(visible_of_base v base).projects v.1 v.2.1⟩

theorem Marked.Q.of_blank (h : blank s = blank t) (q : Marked.Q s) : Marked.Q t :=
  Marked.Q.of_bare (Bare.of_blank h) q

private theorem ready_gap {k : Nat → Bool} (u : Row) :
    Plus.Ready k (u.map blankCell) ↔ Plus.Ready k u := by
  cases u <;> simp [Plus.Ready,blankCell]

/-- A signed renaming induces a renaming of the same selected subrows,
even if the two sets of projection labels are unrelated. -/
theorem Marked.Projects.of_bare (p : Marked.Projects s u) (h : Bare s t) (vt : Proper t) :
    ∃ w, Marked.Projects t w ∧ Bare u w := by
  obtain ⟨k,_,top,bot,m⟩ := p
  obtain ⟨f,d,hf,sf,eq⟩ := h
  let g i := Classical.choose (sf i)
  let r := k ∘ g
  have left (i : Nat) : g (f i) = i := hf _ _ (Classical.choose_spec (sf (f i)))
  have adapt (a b : Row) (e : (a.map blankCell).map (paint f d) = b.map blankCell)
      (ha : Plus.Ready k a) : Plus.Ready r b := by
    rw [←ready_gap b,←e]
    obtain ⟨x,w,rfl,h⟩ := ha
    exact ⟨_,_,rfl,by simp [r,paint,blankCell,left,h]⟩
  have up := adapt s.1 t.1 (congrArg Prod.fst eq) top
  have dn := adapt s.2 t.2 (congrArg Prod.snd eq) bot
  obtain ⟨w,D,z⟩ := Projection.project r vt.1 vt.2.1 up dn
  refine ⟨w,⟨r,D,up,dn,z⟩,?_⟩
  rw [Bare,←m.blank_restrict,←z.blank_restrict,blank_restrictTo,blank_restrictTo,←eq]
  have row (u : Row) :
      (u.map (paint f d)).filter (fun x => r x.name) =
        (u.filter (fun x => k x.name)).map (paint f d) := by
    rw [List.filter_map]
    exact congrArg (List.map _) (List.filter_congr fun x _ => congrArg k (left x.name))
  exact ⟨f,d,hf,sf,Prod.ext (row _).symm (row _).symm⟩

theorem Seven.ClearBase.of_bare (h : Bare s t) (vs : Proper s) (a : Seven.ClearBase s) :
    Proper t ∧ Seven.ClearBase t := by
  have vt := h.proper vs
  obtain ⟨f,num⟩ := Numbering.of_bare vs.1 h
  obtain ⟨u,p,q⟩ := a.base
  obtain ⟨w,r,e⟩ := p.of_bare h vt
  exact ⟨vt,NumberedClear vs num a.clear,w,r,q.of_bare e⟩

theorem Seven.ClearBase.of_blank (h : blank s = blank t) (vs : Proper s)
    (a : Seven.ClearBase s) : Proper t ∧ Seven.ClearBase t :=
  Seven.ClearBase.of_bare (Bare.of_blank h) vs a

/-- The size and support certificate for deletion of i forces precisely
the filter deleting i on both rows. -/
theorem Marked.Projects.blank_erase (h : Marked.Projects s t) (v : Valid s)
    (perm : (names s.1).Perm (i :: names t.1)) :
    blank t = blank (restrictTo (fun x => x != i) s) := by
  obtain ⟨k,_,_,_,m⟩ := h
  have out := (List.nodup_cons.mp (perm.nodup v.1)).1
  have eq (x : Nat) (mem : x ∈ names s.1) : k x = (x != i) := by
    apply Bool.eq_iff_iff.mpr
    simp only [bne_iff_ne]
    constructor
    · rintro keep rfl
      apply out
      rw [m.left]
      exact List.mem_filter.mpr ⟨mem,keep⟩
    · intro ne
      have hx := (List.mem_cons.mp (perm.mem_iff.mp mem)).resolve_left ne
      rw [m.left] at hx
      exact (List.mem_filter.mp hx).2
  rw [←m.blank_restrict]
  apply congrArg blank
  apply Prod.ext
  · exact List.filter_congr (fun _ p => eq _ (List.mem_map_of_mem p))
  · exact List.filter_congr (fun _ p => eq _ (v.2.mem_iff.mpr (List.mem_map_of_mem p)))

/-- Transfer a certified one-name deletion to a different choice of
gap words. Only equality of the two filtered signed name lists is needed. -/
theorem Seven.ClearBase.of_erase (v : Valid s) (p : Marked.Projects s u)
    (perm : (names s.1).Perm (i :: names u.1)) (vu : Proper u) (c : Seven.ClearBase u)
    (h : blank (restrictTo (fun x => x != i) s) = blank w) :
    Proper w ∧ Seven.ClearBase w :=
  Seven.ClearBase.of_blank ((p.blank_erase v perm).trans h) vu c

theorem Marked.Q.of_erase (v : Valid s) (p : Marked.Projects s u)
    (perm : (names s.1).Perm (i :: names u.1)) (q : Marked.Q u)
    (h : blank (restrictTo (fun x => x != i) s) = blank w) : Marked.Q w :=
  Marked.Q.of_blank ((p.blank_erase v perm).trans h) q

end Qwe.Rauzy
