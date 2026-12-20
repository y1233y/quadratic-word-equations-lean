import Qwe.SevenNoBypass

/-! Two projected edges which leave the original cycle of x and
reach the same other cycle must cross the same first hidden pair
in the same direction. Hence T and B already agree at x. -/
namespace Qwe.Rauzy.Seven
open Diagram

variable {F G : Frame} {s t u : State} {m : Place}
    {x y z : Point} {g h : Signed.Row} {w a b : Row} {c : Cell}

private theorem forward_prefix :
    Fuse.forward m x (entry m c) g a ⊆ Fuse.forward m x y g (a ++ c :: b) := by
  induction a generalizing x g with
  | nil => exact fun _ hit => List.mem_cons.mpr (.inl (List.mem_singleton.mp hit))
  | cons e a ih =>
    rw [List.cons_append,Fuse.forward,Fuse.forward]
    intro f hf
    exact List.mem_cons.mpr ((List.mem_cons.mp hf).imp_right (fun h => ih h))

private theorem starts_at (v : Proper s) (d : Displays F m s) (reg : Regular F)
    (p : Marked.Projects s t) (q : Marked.Q t) (six : Marked.mu s = 6)
    (first : Marked.Connected F x (entry m c))
    (blocked : ¬ Joined F m (fun i => Hidden s t i ∧ i ≠ c.name) x (exit m c))
    (endpt : Joined F m (fun i => Hidden s t i ∧ i ≠ c.name) y (exit m c))
    (bot : Fuse.forward m x y g w ⊆ F.bottom)
    (nd : (names w).Nodup) (hidden : ∀ i ∈ names w, Hidden s t i) :
    B F x = entry m c := by
  let A := fun i => Hidden s t i ∧ i ≠ c.name
  have all : F.bottom ⊆ F.top ++ F.bottom := fun _ h => List.mem_append_right _ h
  have hit : c.name ∈ names w := by
    apply Classical.byContradiction
    intro miss
    have path : Joined F m A x y :=
      joined_forward (List.Subset.trans bot all)
        (fun i h => ⟨hidden i h,fun eq => miss (eq ▸ h)⟩)
    exact blocked (.trans path endpt)
  obtain ⟨r,hr,eq⟩ := List.mem_map.mp hit
  obtain ⟨a,b,rfl⟩ := List.append_of_mem hr
  have pref : Fuse.forward m x (entry m r) g a ⊆ F.bottom :=
    List.Subset.trans forward_prefix bot
  rw [names,List.map_append,List.map_cons,List.nodup_append] at nd
  have before : ∀ i ∈ names a, Hidden s t i :=
    fun _ h => hidden _ (by rw [names,List.map_append]; exact List.mem_append_left _ h)
  have join : Joined F m A x (entry m r) :=
    joined_forward (List.Subset.trans pref all)
      (fun i h => ⟨before i h,fun e => nd.2.2 _ h _ List.mem_cons_self (e.trans eq.symm)⟩)
  have same : entry m r = entry m c := by
    by_cases signs : r.sign = c.sign
    · rw [entry,entry,eq,signs]
    have opposite : r.sign = !c.sign := by
      revert signs
      cases r.sign <;> cases c.sign <;> decide
    rw [entry,eq,opposite] at join
    exact False.elim (blocked join)
  rw [same] at pref
  have empty := empty_of_cycle v d reg p q six first (List.Subset.trans pref all) nd.1 before
  rw [empty,Fuse.forward] at pref
  exact Splice.partner_of_mem reg.bottom (pref List.mem_cons_self)

theorem parallel_of_tree (v : Proper s) (d : Displays F m s) (reg : Regular F)
    (p : Marked.Projects s t) (q : Marked.Q t) (six : Marked.mu s = 6)
    (pr : Marked.Projects s u) (vu : Proper u) (e : Displays G m u)
    (rg : Regular G) (root : G.root = F.root) (sub : names t.1 ⊆ names u.1)
    (hx : x ∈ G.points) (diff : ¬ Marked.Connected F x (T G x))
    (same : Marked.Connected F (T G x) (B G x)) : T F x = B F x := by
  obtain ⟨g,w,top,nd,hidden⟩ := projected_segment v d pr vu e rg root sub false hx
    (show T G x = T G x from rfl)
  obtain ⟨h,r,bot,nd',hidden'⟩ := projected_segment v d pr vu e rg root sub true hx
    (show B G x = B G x from rfl)
  change Fuse.forward m x (T G x) g w ⊆ F.top at top
  change Fuse.forward m x (B G x) h r ⊆ F.bottom at bot
  cases w with
  | nil => exact False.elim (diff (.edge (List.mem_append_left _ (top List.mem_cons_self))))
  | cons c w =>
    have first : Marked.Connected F x (entry m c) :=
      .edge (List.mem_append_left _ (top List.mem_cons_self))
    let A := fun i => Hidden s t i ∧ i ≠ c.name
    have blocked : ¬ Joined F m A x (exit m c) := by
      intro path
      have full := Joined.trans (Joined.cycle first.symm) path
      apply hidden_bridge v d reg p q six (hidden _ List.mem_cons_self)
      unfold entry exit at full
      cases e : c.sign <;> rw [e] at full
      · exact full
      · exact .symm full
    have rest : Joined F m A (exit m c) (T G x) := by
      apply joined_forward (w := w) (g := c.gap)
      · exact fun _ hit => List.mem_append_left _ (top (List.mem_cons_of_mem _ hit))
      · exact fun i hit => ⟨hidden _ (List.mem_cons_of_mem _ hit),
          fun eq => (List.nodup_cons.mp nd).1 (eq ▸ hit)⟩
    have last : Joined F m A (B G x) (exit m c) :=
      .symm (.trans rest (.cycle same))
    have other := starts_at v d reg p q six first blocked last bot nd' hidden'
    exact (Splice.partner_of_mem reg.top (top List.mem_cons_self)).trans other.symm

end Qwe.Rauzy.Seven
