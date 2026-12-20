import Qwe.NearRapid
import Qwe.PaperMarkerLists

/-! Lemma 36. Choose the common traversal as the reference orientation
of each positive variable. Marker directions remain arbitrary. A full
rotation of A, possibly paused for a full rotation of y, restores
the contracted state literally. -/
namespace Qwe.Rauzy.Near
open Markers Marked Chains.Distribution
variable {s t : State} {X Y : Lists} {u v : Row} {x y z : Cell} {M : Kit}

/-- Positive rows expressed in common reference directions. -/
def ForwardRow (u : Row) := ∀ x ∈ u, x.sign = false

theorem forward_reference (pr : Proper s) (pos : AllPos s) :
    ∃ d, ForwardRow (rename id d s).1 ∧ ForwardRow (rename id d s).2 ∧
      names (rename id d s).1 = names s.1 ∧ names (rename id d s).2 = names s.2 := by
  refine ⟨signAt s.1,?_,?_,by simp [rename,names,List.map_map,Function.comp_def,paint],
    by simp [rename,names,List.map_map,Function.comp_def,paint]⟩
  · intro x hx
    obtain ⟨y,m,rfl⟩ := List.mem_map.mp hx
    simp [paint,signAt_mem pr.1.1 m]
  · intro x hx
    obtain ⟨y,m,rfl⟩ := List.mem_map.mp hx
    have h := pos y.name (pr.1.2.mem_iff.mpr (List.mem_map_of_mem m))
    simp [paint,h,signAt_mem (pr.1.2.nodup pr.1.1) m]

private theorem ForwardRow.sign (h : ForwardRow u) (i) : signAt u i = false := by
  induction u with
  | nil => rfl
  | cons c u ih =>
    rw [signAt_cons,h c List.mem_cons_self,ih (fun y m => h y (List.mem_cons_of_mem _ m))]
    simp

private theorem ForwardRow.expand (h : ForwardRow u) (M : Kit) (W : Lists) (b) :
    ForwardRow (u.flatMap ((deck W M.top M.bottom).read b)) := by
  intro y hy
  obtain ⟨c,hc,hit⟩ := List.mem_flatMap.mp hy
  rw [Chains.Deck.read,h c hc,Shuffle.chain] at hit
  rcases List.mem_append.mp hit with hit|hit
  · obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hit
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp hz
    rfl
  · rw [List.mem_singleton.mp hit]; rfl

private theorem ForwardRow.preserve {w : Row} (a : ForwardRow u) (b : ForwardRow v)
    (move : Win u v w) : ForwardRow w := by
  cases move with
  | pos _ => exact fun _ m => b _ (List.perm_middle.mem_iff.mp m)
  | @neg x y g t p q _ =>
    have neg := b ⟨x.name,!x.sign,g⟩ (by simp)
    simp [a x List.mem_cons_self] at neg

private theorem forward_only {as : List Act} (path : Path s as t)
    (a : ForwardRow s.1) (b : ForwardRow s.2) : OnlyS as := by
  induction path with
  | nil => intro _ h; contradiction
  | @cons s u t c cs step _ ih =>
    intro z hz
    rcases List.mem_cons.mp hz with rfl|hz
    · rw [step.2]
      cases e : z.1 <;> simp [event,Negative.event,a.sign,b.sign]
    · have turn := step.1
      generalize c.1 = r at turn
      cases turn with
      | top win _ => exact ih a (a.preserve b win) z hz
      | bottom win _ => exact ih (b.preserve a win) b z hz

/-- The positive rotation in both directions costs a bounded number
of runs. The winning move marks the sole change to a list. -/
theorem positive_star (pr : Proper (x::u,v ++ [z]))
    (a : ForwardRow (x::u)) (b : ForwardRow (v ++ [z])) (last : z.name = x.name)
    {j : Nat} (mem : j ∈ names (x::u)) (diff : x.name ≠ j) :
    Rapid (x::u,v ++ [z]) x.name false j false ∧
      Rapid (x::u,v ++ [z]) j false x.name false := by
  have right := pr.1.2.mem_iff.mp mem
  change j ∈ names (v ++ [z]) at right
  simp only [names,List.map_append,List.mem_append,List.map_singleton,List.mem_singleton,last] at right
  obtain ⟨y,hy,rfl⟩ := List.mem_map.mp (right.resolve_right (Ne.symm diff))
  obtain ⟨q,r,eq⟩ := List.append_of_mem hy
  have hx := a x List.mem_cons_self
  have hz := b z (List.mem_append_right _ List.mem_cons_self)
  have sy := b y (List.mem_append_left _ hy)
  subst v
  have e := star pr.1 last (hz.trans hx.symm)
    ((a.sign y.name).trans sy.symm)
  rwa [hx,sy] at e

/-- Transfer plan for a positive pair in standard form. Both heads
are included in the statement so the choice of the buffer is explicit.
The permutation premise compares the *signed* markers. -/
theorem standard_plan (pr : Proper (x::u,(y::v) ++ [z]))
    (a : ForwardRow (x::u)) (b : ForwardRow ((y::v) ++ [z])) (last : z.name = x.name)
    (clean : Clean (names (x::u)) X) (target : Clean (names (x::u)) Y)
    (same : ((names (x::u)).flatMap X).Perm ((names (x::u)).flatMap Y)) :
    Plan (Rapid (x::u,(y::v) ++ [z])) (mass (names (x::u)) X * 4) X Y := by
  have m : y.name ∈ names (x::u) := pr.1.2.mem_iff.mpr List.mem_cons_self
  have diff : x.name ≠ y.name := Select.xy pr
  have h : PaperLists.Star (Rapid (x::u,(y::v) ++ [z])) (names (x::u)) x.name y.name :=
    ⟨List.mem_cons_self,m,diff,fun _ mem ne => (positive_star pr a b last mem ne).1,
      fun _ mem ne => (positive_star pr a b last mem ne).2⟩
  apply PaperLists.linear h (PaperLists.unchanged (h.out _ h.buffer h.diff)) pr.1.1 clean.1 target
  simpa using same

/-- Lemma 36 in normalized references. In fact the argument only
requires the top head to be last below. The bound is 268 times
the number of markers, independently of the contracted length.
The target is taken up to renaming and reference signs, as in §5.2. -/
theorem lemma36 (M : Kit) (pr : Proper s)
    (a : ForwardRow s.1) (b : ForwardRow s.2)
    (std : ∃ x y z u v, s = (x::u,(y::v) ++ [z]) ∧ z.name = x.name)
    (clean : Clean (names s.1) X) (target : Clean (names s.1) Y)
    (same : ((names s.1).flatMap X).Perm ((names s.1).flatMap Y)) :
    ∃ as t, Path (Cuts.expand M s X) as t ∧ Equivalent t (Cuts.expand M s Y) ∧
      OnlyS as ∧ runs as ≤ 268 * mass (names s.1) X := by
  obtain ⟨x,y,z,u,v,rfl,last⟩ := std
  have plan := standard_plan pr a b last clean target same
  obtain ⟨as,t,path,eq,cap⟩ := fast_plan M pr clean plan
  exact ⟨as,t,path,eq,forward_only path (a.expand M X false) (b.expand M X true),by dsimp only; omega⟩

end Qwe.Rauzy.Near
