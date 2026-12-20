import Qwe.SevenNoBypass

/-! Two projections retain the opposite ends of one old edge. Their
partners cannot coincide. Read both expanded gaps from the proposed
common partner. At each skipped name the two readings must agree. -/
namespace Qwe.Rauzy.Seven
open Diagram Inversion

variable {s t u w : State} {F G H : Frame} {m : Place} {i j : Nat}
  {a b : Bool} {z : Point} {l r : Row} {g h : Signed.Row}

private theorem forward_conflict (v : Proper s) (d : Displays F m s) (reg : Regular F)
    (p : Marked.Projects s t) (q : Marked.Q t) (hi : Hidden s t i) (hj : Hidden s t j)
    (side : Bool) (edge : partner (endpoints (F.row side)) (m i b) = m j a)
    (zx : z ≠ m i b) (zy : z ≠ m j a)
    (left : Fuse.forward m z (m i b) g l ⊆ F.row side)
    (right : Fuse.forward m z (m j a) h r ⊆ F.row side)
    (ls : ∀ k ∈ names l, Hidden s t k ∧ k ≠ i)
    (rs : ∀ k ∈ names r, Hidden s t k ∧ k ≠ j) : False := by
  have nd := reg.row_nodup side
  induction l generalizing z g h r with
  | nil =>
    have back := Splice.partner_of_mem nd (d.reverse (left List.mem_cons_self))
    exact zy (back.symm.trans edge)
  | cons c l ih =>
    cases r with
    | nil =>
      have back := Splice.partner_of_mem nd (d.reverse (right List.mem_cons_self))
      have turn := ((d.gap_perfect reg side).closed (hi.points v d reg b)).2.2
      rw [edge] at turn
      exact zx (back.symm.trans turn)
    | cons e r =>
      have same : entry m c = entry m e :=
        (Splice.partner_of_mem nd (left List.mem_cons_self)).symm.trans
          (Splice.partner_of_mem nd (right List.mem_cons_self))
      obtain ⟨hc,nc⟩ := ls c.name List.mem_cons_self
      obtain ⟨he,ne⟩ := rs e.name List.mem_cons_self
      obtain ⟨name,sign⟩ := hc.pin_inj v p q.1 d reg he.1 same
      have next : exit m c = exit m e := by rw [exit,exit,name,sign]
      have nx : exit m c ≠ m i b :=
        fun eq => nc (hc.pin_inj v p q.1 d reg hi.1 eq).1
      have ny : exit m c ≠ m j a :=
        fun eq => ne (he.pin_inj v p q.1 d reg hj.1 (next.symm.trans eq)).1
      refine ih (g := c.gap) (h := e.gap) (r := r) nx ny ?_ ?_
        (fun _ m => ls _ (List.mem_cons_of_mem _ m))
        (fun _ m => rs _ (List.mem_cons_of_mem _ m))
      · exact fun _ m => left (List.mem_cons_of_mem _ m)
      · rw [next]
        exact fun _ m => right (List.mem_cons_of_mem _ m)

private theorem skipped {k : Nat} (perm : (names u.1).Perm (i :: names t.1))
    (a : Hidden s u k) : Hidden s t k ∧ k ≠ i :=
  ⟨⟨a.1,fun h => a.2 (perm.mem_iff.mpr (List.mem_cons_of_mem _ h))⟩,
    fun h => a.2 (perm.mem_iff.mpr (List.mem_cons.mpr (.inl h)))⟩

theorem no_double_row (v : Proper s) (d : Displays F m s) (reg : Regular F)
    (p : Marked.Projects s t) (q : Marked.Q t) (hi : Hidden s t i) (hj : Hidden s t j)
    (pu : Marked.Projects s u) (vu : Proper u) (nu : (names u.1).Perm (i :: names t.1))
    (du : Displays G m u) (rg : Regular G) (gu : G.root = F.root)
    (pw : Marked.Projects s w) (vw : Proper w) (nw : (names w.1).Perm (j :: names t.1))
    (dw : Displays H m w) (rh : Regular H) (hw : H.root = F.root)
    (side : Bool) {a b : Bool} {z : Point}
    (edge : partner (endpoints (F.row side)) (m i b) = m j a)
    (first : partner (endpoints (G.row side)) (m i b) = z)
    (second : partner (endpoints (H.row side)) (m j a) = z) : False := by
  have x := pin_points du rg vu i (nu.mem_iff.mpr List.mem_cons_self) b
  have y := pin_points dw rh vw j (nw.mem_iff.mpr List.mem_cons_self) a
  have up := (du.gap_perfect rg side).closed x
  have down := (dw.gap_perfect rh side).closed y
  rw [first] at up
  rw [second] at down
  obtain ⟨_,_,left,_,ls⟩ := projected_segment v d pu vu du rg gu
    (List.Subset.refl _) side up.1 up.2.2
  obtain ⟨_,_,right,_,rs⟩ := projected_segment v d pw vw dw rh hw
    (List.Subset.refl _) side down.1 down.2.2
  exact forward_conflict v d reg p q hi hj side edge up.2.1 down.2.1 left right
    (fun _ m => skipped nu (ls _ m)) (fun _ m => skipped nw (rs _ m))

theorem no_double (v : Proper s) (d : Displays F m s) (reg : Regular F)
    (p : Marked.Projects s t) (q : Marked.Q t) (hi : Hidden s t i) (hj : Hidden s t j)
    (pu : Marked.Projects s u) (vu : Proper u) (nu : (names u.1).Perm (i :: names t.1))
    (du : Displays G m u) (rg : Regular G) (gu : G.root = F.root)
    (pw : Marked.Projects s w) (vw : Proper w) (nw : (names w.1).Perm (j :: names t.1))
    (dw : Displays H m w) (rh : Regular H) (hw : H.root = F.root)
    {a b : Bool} {z : Point}
    (edge : T F (m i b) = m j a) (first : T G (m i b) = z) (second : T H (m j a) = z) :
    False :=
  no_double_row v d reg p q hi hj pu vu nu du rg gu pw vw nw dw rh hw false edge first second

end Qwe.Rauzy.Seven
