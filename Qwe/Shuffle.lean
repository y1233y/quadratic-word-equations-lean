import Qwe.ShuffleShift
import Qwe.AssemblyClaims

/-! Canonical transport and a single directed marker transfer, §§13.2–3. -/
namespace Qwe.Rauzy.Shuffle
open Chains

variable {A B : Markers.Lists} {s t : State} {a : Act} {as : List Act}
  {k : Nat} {b : Bool}

private theorem constant {n : Nat} (h : as.map Prod.fst = List.replicate n b) : runs as ≤ 1 := by
  induction as generalizing n with
  | nil => decide
  | cons a t ih =>
    cases n with
    | zero => cases h
    | succ n =>
      rw [List.replicate_succ] at h
      obtain ⟨e,q⟩ := List.cons.inj h
      have le := ih q
      cases t with
      | nil => exact Nat.le_refl _
      | cons c l =>
        have ec : c.1 = b := by
          cases n
          · cases q
          · rw [List.replicate_succ] at q
            exact (List.cons.inj q).1
        rw [runs,e,ec,ite_eq_left rfl,Nat.zero_add]
        exact le

private theorem three {i j : Nat}
    (h : as.map Prod.fst = List.replicate i false ++ true :: List.replicate (j+1) false) :
    runs as ≤ 3 := by
  obtain ⟨l,r,rfl,hl,hr⟩ := List.map_eq_append_iff.mp h
  have a := constant hl
  obtain ⟨c,z,rfl,_,hz⟩ := List.map_eq_cons_iff.mp hr
  have b := constant hz
  have single : runs [c] = 1 := rfl
  have bound := runs_append_le l (c::z)
  have bound' := runs_append_le [c] z
  rw [List.singleton_append] at bound'
  omega

theorem mirror_move (m : Move s a t) : Turn s.swap (!a.1) t.swap := by
  have flip {u : State} (h : Distinct u) : Distinct u.swap := by
    obtain ⟨i,j,p,q,h,g,d⟩ := h
    exact ⟨j,i,q,p,g,h,d.symm⟩
  rcases a with ⟨b,e⟩
  have turn : Turn s b t := m.1
  cases turn with
  | top w d => exact Turn.bottom w (flip d)
  | bottom w d => exact Turn.top w (flip d)

private theorem swap_path (p : Path s as t) :
    ∃ bs, Path s.swap bs t.swap ∧ bs.map Prod.fst = (as.map Prod.fst).map Bool.not := by
  induction p with
  | nil => exact ⟨[],.nil _,rfl⟩
  | @cons s t u a as m _ ih =>
    obtain ⟨bs,r,e⟩ := ih
    exact ⟨(step s.swap (!a.1))::bs,.cons ⟨mirror_move m,rfl⟩ r,congrArg (List.cons _) e⟩

private theorem swapped {bs : List Act}
    (e : bs.map Prod.fst = (as.map Prod.fst).map Bool.not) : runs bs = runs as := by
  induction as generalizing bs with
  | nil => cases bs <;> simp_all
  | cons x xs ih =>
    cases bs with
    | nil => cases e
    | cons y ys =>
      obtain ⟨h,j⟩ := List.cons.inj e
      have eq := ih j
      cases xs with
      | nil =>
        cases ys
        · rfl
        · cases j
      | cons x' xs =>
        cases ys with
        | nil => cases j
        | cons y' ys =>
          have ey : y'.1 = !x'.1 := (List.cons.inj j).1
          rw [runs,runs,eq,h,ey]
          simp

theorem swap_cost (c : Cost k s t) : Cost k s.swap t.swap := by
  obtain ⟨as,w,p,⟨f,d,i,j,rfl⟩,le⟩ := c
  obtain ⟨bs,r,e⟩ := swap_path p
  exact ⟨_,_,r,⟨f,d,i,j,rfl⟩,by rwa [swapped e]⟩

variable (top bottom : Nat → Signed.Row)

private theorem mirror_cells (A : Markers.Lists) (b : Bool) (x : Cell) :
    (cards top bottom A).read b x = (cards bottom top A).read (!b) x := by
  apply Strand.row_eq
  · simp [Deck.read_pins,cards,Distribution.deck,Distribution.link,Function.comp_def]
  · cases b <;> simp [Distribution.words,cards]

theorem swap_expand (A : Markers.Lists) (s : State) :
    ((cards top bottom A).expand s).swap = (cards bottom top A).expand s.swap := by
  unfold Deck.expand Chains.expand
  rw [funext (mirror_cells top bottom A true),funext (mirror_cells top bottom A false)]
  rfl

private theorem top_transport (v : Valid s) (h : Turn s false t)
    (clean : (Markers.ids (names s.1) A).Nodup) :
    Cost 1 ((cards top bottom A).expand s) ((cards top bottom A).expand t) := by
  obtain ⟨c,rfl,rfl⟩ := Board.of_turn h v
  have nd := Distribution.Unique.disjoint (lists := A) (u := c.input.1) top bottom clean v.1
  obtain ⟨as,u,p,e,w,_⟩ := c.transport v h nd
  exact ⟨_,_,p,e,constant w⟩

private theorem clean_swap (v : Valid s) (clean : (Markers.ids (names s.1) A).Nodup) :
    (Markers.ids (names s.swap.1) A).Nodup :=
  ((v.2.flatMap_right A).map Prod.fst).nodup clean

theorem transport (v : Proper s) (m : Move s a t) (_i : Irred t)
    (clean : Markers.Clean (names s.1) A) :
    Cost 1 ((cards top bottom A).expand s) ((cards top bottom A).expand t) := by
  cases e : a.1
  · exact top_transport top bottom v.1 (e ▸ m.1) clean.2
  · have g := mirror_move m
    rw [e] at g
    have x := top_transport bottom top (s := s.swap) (t := t.swap)
      ⟨v.1.2.nodup v.1.1,v.1.2.symm⟩ g (clean_swap v.1 clean.2)
    have q := swap_cost x
    rwa [swap_expand,swap_expand] at q

theorem shift (v : Proper s) (m : Move s a t) (_i : Irred t)
    (clean : Markers.Clean (names s.1) A) (h : Markers.Shift (Markers.Dart s a) A B) :
    Cost 3 ((cards top bottom A).expand s) ((cards top bottom B).expand t) := by
  cases e : a.1
  · obtain ⟨as,u,i,j,p,k,w⟩ := top_shift top bottom v.1 m e clean.2 h
    exact ⟨_,_,p,k,three w⟩
  · have g := mirror_move m
    rw [e] at g
    have opp : Move s.swap (step s.swap false) t.swap := ⟨g,rfl⟩
    have same : Markers.Dart s a = Markers.Dart s.swap (step s.swap false) := by
      unfold Markers.Dart
      rw [e]
      rfl
    rw [same] at h
    obtain ⟨as,u,i,j,p,k,w⟩ := top_shift bottom top ⟨v.1.2.nodup v.1.1,v.1.2.symm⟩ opp rfl
      (clean_swap v.1 clean.2) h
    have x : Cost 3 ((cards bottom top A).expand s.swap) ((cards bottom top B).expand t.swap) :=
      ⟨_,_,p,k,three w⟩
    have q := swap_cost x
    rwa [swap_expand,swap_expand] at q

end Qwe.Rauzy.Shuffle
