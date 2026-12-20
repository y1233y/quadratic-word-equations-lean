import Qwe.ReturnShort
import Qwe.ReturnRoute
import Qwe.InducedLift

import Qwe.InducedSolution

/-! General Lemma 34. For distance one, choose the first crossing
in the top order. The prefix preceding it is contained in the prefix
before q below. Equality would contradict irreducibility. -/
namespace Qwe.Rauzy.Return
open Select
variable {s t : State} {d r : Bool} {j q z w : Nat} {e : Act} {K : Nat → Prop}
namespace Induced

theorem adjacent (v : Orders t K j) (r : Bool) (a : K q)
    (other : ∃ x, K x ∧ x ≠ q) :
    ∃ z, K z ∧ Induced.Cross t r z q := by
  obtain ⟨x,hx,ne⟩ := other
  have path := v.core.connected v.valid r hx a
  have last {y : Nat} (p : InversionPath t K r x y) (diff : x ≠ y) :
      ∃ z, K z ∧ Induced.Cross t r z y := by
    cases p with
    | start => exact (diff rfl).elim
    | step pre _ edge =>
      exact ⟨_,by cases pre <;> assumption,edge⟩
  exact last path ne

namespace Diagram
variable (a : Diagram s t K r j q) (clean : ¬Small s r)
include a clean

theorem on_right : pos t r j < pos t r q := by
  have h := a.selected
  have v := a.orders
  have ne := v.diff h r
  apply Classical.byContradiction
  intro bad
  have left : pos t r q < pos t r j := by omega
  obtain ⟨w,aw,lw⟩ := a.late
  have nw : w ≠ q := by intro eq; rw [eq] at lw; omega
  have after (y) (hy : K y) (ly : pos t r j < pos t r y) :
      pos t (!r) q < pos t (!r) y := by
    have ny : y ≠ q := by intro eq; rw [eq] at ly; omega
    have diff := different v.valid (!r) (v.core.mem _ hy) (v.core.mem _ h) ny
    have no := a.test_across clean hy ny left ly
    have nr : ¬ pos t (!r) y < pos t (!r) q := fun lt => no lt (a.after h)
    omega
  have dw := after w aw lw
  obtain ⟨z,az,cross⟩ := adjacent v r h ⟨w,aw,nw⟩
  have nz : z ≠ q := by intro eq; subst z; simp [Induced.Cross] at cross
  have zj := v.diff az r
  have before : pos t r z < pos t r j := by
    by_cases gt : pos t r j < pos t r z
    · have := after z az gt
      unfold Induced.Cross at cross; omega
    omega
  have zw : z ≠ w := fun eq => by rw [eq] at before; omega
  have zd := different v.valid (!r) (v.core.mem _ az) (v.core.mem _ aw) zw
  rcases cross with ⟨zq,qz⟩ | ⟨qz,zq⟩
  · rcases Nat.lt_or_gt_of_ne zd with lt|lt
    · exact a.test_one clean az nz aw nw zw zq left lw qz lt (a.after aw)
    · exact a.test_two clean az nz aw nw zw zq left lw dw lt (a.after az)
  · exact a.test_three clean az nz aw nw zw qz before lw zq dw (a.after aw)

theorem block (aw : K w) (wj : pos t r w < pos t r j)
    (qw : pos t (!r) q < pos t (!r) w) (az : K z)
    (zq : pos t (!r) z < pos t (!r) q) : pos t r z < pos t r w := by
  have v := a.orders
  have h := a.selected
  have jq := a.on_right clean
  have nw : w ≠ q := fun eq => by rw [eq] at qw; omega
  have nz : z ≠ q := fun eq => by rw [eq] at zq; omega
  have zw : z ≠ w := fun eq => by rw [eq] at zq; omega
  have x := different v.valid r (v.core.mem _ az) (v.core.mem _ aw) zw
  have y := different v.valid r (v.core.mem _ az) (v.core.mem _ h) nz
  have m := v.diff az r
  apply Classical.byContradiction
  intro no
  by_cases zj : pos t r z < pos t r j
  · exact a.test_four clean aw nw az nz zw (by omega) zj jq zq qw (a.after aw)
  by_cases low : pos t r z < pos t r q
  · exact a.test_five clean aw nw az nz zw wj (by omega) low zq qw (a.after aw)
  exact a.test_six clean aw nw az nz zw wj jq (by omega) zq qw (a.after aw)

omit a clean in
theorem leftmost (f : Nat → Nat) (P : Nat → Prop) (h : P w) :
    ∃ p, P p ∧ ∀ z, P z → f p ≤ f z := by
  generalize eq : f w = n
  induction n using Nat.strongRecOn generalizing w with
  | ind n ih =>
    by_cases smaller : ∃ z, P z ∧ f z < n
    · obtain ⟨z,hz,lt⟩ := smaller
      exact ih (f z) lt hz rfl
    · exact ⟨w,h,fun z hz => by rw [eq]; exact Nat.le_of_not_gt (fun lt => smaller ⟨z,hz,lt⟩)⟩

omit clean in
/-- For the first eligible p, find z in the difference of the two
prefixes. The lower prefix is nonempty by the nonexceptional case. -/
theorem extra (jq : pos t r j < pos t r q)
    (before : ∃ i, K i ∧ pos t (!r) i < pos t (!r) q)
    (aw : K w) (wj : pos t r w < pos t r j) (qw : pos t (!r) q < pos t (!r) w)
    (first : ∀ i, K i → pos t r i < pos t r j → pos t (!r) q < pos t (!r) i →
      pos t r w ≤ pos t r i) :
    ∃ z, K z ∧ pos t (!r) z < pos t (!r) q ∧ pos t r w < pos t r z := by
  let A := fun i => pos t (!r) i < pos t (!r) q
  have v := a.orders
  have sub (i) (ai : K i) (iw : pos t r i < pos t r w) : A i := by
    have ne : i ≠ q := fun eq => by rw [eq] at iw; omega
    have diff := different v.valid (!r) (v.core.mem _ ai) (v.core.mem _ a.selected) ne
    have := first _ ai (by omega)
    unfold A
    omega
  apply Classical.byContradiction
  intro none
  have same (i) (ai : K i) (u : A i) : pos t r i < pos t r w := by
    unfold A at u
    have ne : i ≠ w := fun eq => by rw [eq] at u; omega
    have diff := different v.valid r (v.core.mem _ ai) (v.core.mem _ aw) ne
    exact Nat.lt_of_le_of_ne (Nat.le_of_not_gt fun lt => none ⟨i,ai,u,lt⟩) diff
  have all : ∀ i, K i → A i := by
    apply v.core.whole A before
    intro b i z ai az hz lt
    rcases nondist r b with rfl|rfl
    · exact sub i ai (Nat.lt_trans lt (same z az hz))
    · exact Nat.lt_trans lt hz
  exact Nat.lt_irrefl _ (all q a.selected)

theorem distant : Distant s t K r j q := by
  have v := a.orders
  have jq := a.on_right clean
  have before := a.choice.resolve_left (fun n => Nat.lt_asymm jq n)
  refine ⟨a,jq,?_⟩
  intro w aw wj
  have ne : w ≠ q := fun eq => by rw [eq] at wj; omega
  have diff := different v.valid (!r) (v.core.mem _ aw) (v.core.mem _ a.selected) ne
  apply Classical.byContradiction
  intro bad
  let P := fun i => K i ∧ pos t r i < pos t r j ∧ pos t (!r) q < pos t (!r) i
  obtain ⟨p,⟨ap,pj,qp⟩,first⟩ := leftmost (pos t r) P (w := w) ⟨aw,wj,by omega⟩
  obtain ⟨z,az,zq,pz⟩ := a.extra jq before ap pj qp
    (fun i hi ij qi => first i ⟨hi,ij,qi⟩)
  exact Nat.lt_asymm pz (a.block clean ap pj qp az zq)

end Diagram

/-- Either a projection on at most five letters retaining the two
heads passes Definition 31, or the full state has a short round trip
to a four-marked state. The signs and orders in Diagram are only
specified on the retained names. There is no R-step premise. -/
theorem lemma34 (a : Diagram s t K r j q) :
    Small s r ∨ ∃ z, Proper z ∧ Marked.four z ∧
      Cost (pathCost 6*s.1.length) s z ∧ Cost (pathCost 6*s.1.length) z s := by
  by_cases hit : Small s r
  · exact .inl hit
  obtain ⟨_,_,_,frame⟩ := Induced.frame (a.distant hit)
  exact .inr (frame.trip solution a.start)

end Induced

theorem Insertion.long (a : Insertion s e t d r j) (clean : Clean s) : Long s e t d r j := by
  have h := a.diagram.distant (Induced.no_small clean r)
  exact ⟨a,h.right,a.choice.resolve_left (Nat.lt_asymm h.right),h.remote⟩

theorem trip {K : Nat} (solution : Induced.Solution K) : LongTrip (Induced.pathCost K) := by
  intro s e t d r j h
  obtain ⟨_,_,_,frame⟩ := Induced.frame
    (Induced.Distant.mk h.toInsertion.diagram h.after h.remote)
  exact frame.trip solution h.move.start

end Qwe.Rauzy.Return
