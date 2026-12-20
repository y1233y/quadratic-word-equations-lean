import Qwe.Block
import Qwe.RauzyCore
import Qwe.Pack

/-! Read a run back in the balanced system, with arbitrary fixed suffixes. -/
namespace Qwe.Rauzy

variable {s t u : State} {as : List Act} {a : Act}
  {m : Signed.Eqn} {sys : Signed.Sys}

theorem Win.block {u v w : Row} (h : Win u v w) (m : Signed.Eqn) :
    Signed.TopBlock (pack u ++ m.1,pack v ++ m.2) (pack u ++ m.1,pack w ++ m.2) := by
  cases h with
  | @pos x y g r u v diff =>
    refine ⟨x.name,x.sign,x.gap ++ pack r ++ m.1,?_,rfl,
      (.var y.name,y.sign)::y.gap,pack u,g ++ pack v ++ m.2,x.sign,?_,?_⟩ <;>
      simp [List.append_assoc]
  | @neg x y g r u v diff =>
    refine ⟨x.name,x.sign,x.gap ++ pack r ++ m.1,?_,rfl,
      (.var y.name,y.sign)::y.gap,pack u,g ++ pack v ++ m.2,!x.sign,?_,?_⟩ <;>
      simp [List.append_assoc,Signed.bar]

theorem Move.block (h : Move s a t) (m : Signed.Eqn) :
    Signed.SideBlock a.1 (unpack s m) (unpack t m) := by
  cases a with
  | mk b e =>
    have h' : Turn s b t := h.1
    cases h' with
    | top w _ => exact w.block m
    | bottom w _ => exact w.block m.swap

theorem Path.balanced (p : Path s as t) (bal : Signed.Balanced (unpack s m :: sys)) :
    Signed.Balanced (unpack t m :: sys) := by
  induction p with
  | nil => exact bal
  | cons h _ ih => exact ih ((h.block _).balanced bal)

private theorem first_block (p : Path s (a::as) t) (bal : Signed.Balanced (unpack s m :: sys)) :
    ∃ u k, Signed.SideBlock a.1 (unpack s m) (unpack u m) ∧
      Signed.Derivation (unpack u m :: sys) (unpack t m :: sys) k ∧ k+1 = runs (a::as) := by
  induction as generalizing a s with
  | nil =>
    cases p with
    | cons h q =>
      cases q
      exact ⟨_,0,h.block m,.refl _,rfl⟩
  | cons b bs ih =>
    cases p with
    | @cons _ u _ _ _ h q =>
      have bb := h.block m
      have bv := bb.balanced bal
      obtain ⟨v,k,block,der,cost⟩ := ih q bv
      rw [runs,← cost]
      split
      next eq =>
        rw [← eq] at block
        exact ⟨v,k,bb.trans block bal,der,by omega⟩
      next => exact ⟨u,k+1,bb,.step (block.piece bv) der,by omega⟩

theorem Path.derive (p : Path s as t) (bal : Signed.Balanced (unpack s m :: sys)) :
    Signed.Derivation (unpack s m :: sys) (unpack t m :: sys) (runs as) := by
  cases as with
  | nil => cases p; exact .refl _
  | cons a as =>
    obtain ⟨u,k,block,der,cost⟩ := first_block p bal
    rw [← cost]
    exact .step (block.piece bal) der
end Qwe.Rauzy
