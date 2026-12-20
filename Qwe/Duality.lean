import Qwe.Bridge
import Qwe.Tag
import Qwe.Pair
import Qwe.Size
import Qwe.BackLayout

/-! # Boundary matching (Lemma 5)

Construct the joint system using a minimum-length solution only in
the forward direction. Each subsequent signed solution can be decoded
using the same layout, with no assumptions on its slot lengths.
-/
namespace Qwe
namespace Dual

private theorem prepared {r : Rows} {g : Val} {cs : List CTag} {xs : List Nat}
    (sol : sysSolves g (forget r))
    (ne : ∀ e ∈ forget r, e.1 ≠ [] ∧ e.2 ≠ [])
    (mk : (marks r).Perm (collection cs xs)) (live : ∀ x ∈ xs, g x ≠ []) :
    soundRows g r := by
  intro e mem
  have hm : (e.1.map untag,e.2.map untag) ∈ forget r := List.mem_map.mpr ⟨e,mem,rfl⟩
  obtain ⟨a,b⟩ := ne _ hm
  refine ⟨fun h => a (by simp [h]),fun h => b (by simp [h]),?_,sol _ hm⟩
  intro x d m
  have h := mk.mem_iff.mp (List.mem_flatMap.mpr ⟨e,mem,m⟩)
  apply live x
  cases d <;> simpa [collection] using h

/-- The graph construction obligation previously left open by Bridge. -/
theorem matching_construction : MatchingConstruction := by
  intro s h q best _
  obtain ⟨t,g,sol,ne,good,small,con,undo,anchored⟩ := preprocess q best
  obtain ⟨r,cs,xs,fr,nc,nx,mk,live,hc,hm⟩ := tag good
  subst t
  have ok := prepared sol ne mk live
  obtain ⟨bs,p,z,layout,sat⟩ := build_layout ok mk nc nx anchored
  have bal := layout.balanced
  have sz := layout_size_exact mk layout (fun e m => ⟨(ok e m).1,(ok e m).2.1⟩)
  have number := layout.ends_length
  have lengths := marks_length mk
  have count : p.length ≤ sysSize s := by omega
  refine ⟨forget r,equations p,undo,bal,by omega,⟨z,sat⟩,?_⟩
  intro y hy
  obtain ⟨f,l,u,starts,v,routed⟩ :=
    layout.routes (fun e m => ⟨(ok e m).1,(ok e m).2.1⟩) nc nx mk hy
  exact ⟨f,l,u,starts,by rw [v]; exact Nat.add_le_add_left count _,routed⟩

end Dual

/-- Lemma 5. No external hypothesis on matchings, paths or lengths. -/
theorem boundary_reduction : BoundaryReduction :=
  boundary_of_matching Dual.matching_construction

theorem lemma5 (s : System) (q : sysQuad s) (sat : ∃ h, sysSolves h s) :
    ∃ t : Signed.Sys, Signed.Balanced t ∧ Signed.size t ≤ 3 * sysSize s ∧
      (∃ g, Signed.Solves g t) ∧
      ∀ g, Signed.Solves g t →
        ∃ h, sysSolves h s ∧ common h s ≤ Signed.H g t + sysSize s :=
  boundary_reduction s q sat

/-- Only the signed path-shortening hypothesis remains here. -/
theorem certificates_of_shortening {K : Nat} (one : Signed.ShortenOne K 13) :
    ∃ C, CertificateBound C 15 :=
  main_from_local boundary_reduction one

end Qwe
