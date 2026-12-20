import Qwe.FollowPath
import Qwe.Rotation

/-!
# Accepting path length (Lemma 7)

We track an unfinished run before the current equation. At a switch
or size decrease we replace that run by a path with the same endpoints.
The one-step inequality from Lemma 9 accounts for bit lengths globally.
-/
namespace Qwe
open Runs

theorem Path.join {k l : Nat} {e f g : Eqn} (a : Path k e f) (b : Path l f g) :
    Path (k + l) e g := by
  induction a with
  | nil => simpa using b
  | cons s _ ih => rw [Nat.succ_add]; exact .cons s (ih b)

namespace Bound

abbrev Prev := Option (Move Sym)
def oriented (side : Bool) (e : Eqn) : Eqn := if side then e.swap else e

theorem size_oriented (side : Bool) (e : Eqn) : size (oriented side e) = size e := by
  cases side <;> simp [oriented, size, Nat.add_comm]

def front (e : Eqn) (b : Bool) (a : Sym) : Prop :=
  ∃ u, (oriented b e).1 = a :: u

theorem front.unique {e : Eqn} {b : Bool} {a x : Sym}
    (ha : front e b a) (hx : front e b x) : a = x := by
  obtain ⟨_,r⟩ := ha
  obtain ⟨_,s⟩ := hx
  exact (List.cons.inj (r.symm.trans s)).1

structure Single (m : Move Sym) (e f : Eqn) : Prop where
  win : front e m.side m.winner
  loss : front e (!m.side) m.loser
  stays : front f m.side m.winner
  run : ∃ x, m.winner = .var x ∧ LeftRun x 1 (oriented m.side e) (oriented m.side f)

def Pending (labels : List Sym) (p : Prev) (a e : Eqn) : Prop :=
  match p with
  | none => a = e
  | some m => m.winner ∈ labels ∧ front e m.side m.winner ∧
      ∃ x k, m.winner = .var x ∧ LeftRun x k (oriented m.side a) (oriented m.side e)

def active : Prev → Nat
  | none => 0
  | some _ => 1

variable {e f a : Eqn} {labels : List Sym} {h g : Val}
  {p : Prev} {m : Move Sym} {N L : Nat}

theorem single_of_good (d : Good h e g f) (cov : Covers labels e) (same : size f = size e) :
    ∃ m, Single m e f ∧ Subtract labels (wt h) m (wt g) := by
  cases d with
  | @eraseL x u v =>
    have hu := erase_len x u
    have hv := erase_len x v
    simp only [size, List.length_cons] at same
    omega
  | @eraseR x u v =>
    have hu := erase_len x u
    have hv := erase_len x v
    simp only [size, List.length_cons] at same
    omega
  | cancel => simp only [size, List.length_cons] at same; omega
  | @extendL x y u v z hn hy hx =>
    have mem := cov x (by simp [occ]; omega)
    refine ⟨⟨false, .var x, y⟩, ?_, subtraction false mem hy hx⟩
    exact ⟨⟨u,rfl⟩, ⟨v,rfl⟩, ⟨ext x y u,rfl⟩, x, rfl, .cons hn same (.nil _)⟩
  | @extendR x y u v z hn hy hx =>
    have mem := cov x (by simp [occ]; omega)
    refine ⟨⟨true, .var x, y⟩, ?_, subtraction true mem hy hx⟩
    have eq : size (.var x :: ext x y v, ext x y u) = size (.var x :: v, y :: u) := by
      simp only [size] at same ⊢
      omega
    exact ⟨⟨v,rfl⟩, ⟨u,rfl⟩, ⟨ext x y v,rfl⟩, x, rfl, .cons hn eq (.nil _)⟩

theorem Pending.follows (q : Pending labels p a e) (s : Single m e f) :
    Follows p m := by
  cases p with
  | none => trivial
  | some r =>
    have b : front e r.side r.winner := q.2.1
    simp only [Follows]
    split
    next he => exact s.win.unique (he ▸ b)
    next hn =>
      have he : r.side = !m.side := by cases hr : r.side <;> cases hm : m.side <;> simp_all
      exact s.loss.unique (he ▸ b)

theorem Pending.extend (q : Pending labels p a e) (s : Single m e f)
    (hs : newRun p m = 0) : Pending labels (some m) a f := by
  cases p with
  | none => simp [newRun] at hs
  | some r =>
    have hw := q.follows s
    have he : r.side = m.side := by
      by_cases he : r.side = m.side
      · exact he
      · simp [newRun,he] at hs
    simp only [Follows, ite_eq_left he] at hw
    obtain ⟨mem, _, x,k,hx,rn⟩ := q
    obtain ⟨y,hy,st⟩ := s.run
    have xy := Sym.var.inj (hx.symm.trans (hw.symm.trans hy))
    subst y
    rw [he] at rn
    exact ⟨hw ▸ mem, s.stays, x, k+1, hy, rn.trans st⟩

theorem Single.start (s : Single m e f) (mem : m.winner ∈ labels) :
    Pending labels (some m) e f := by
  obtain ⟨x, hx, st⟩ := s.run
  exact ⟨mem,s.stays,x,1,hx,st⟩

theorem Pending.flush (q : Pending labels p a e) (cap : size e ≤ N) :
    ∃ k, k ≤ N * active p ∧ Path k a e := by
  cases p with
  | none =>
    change a = e at q
    subst a
    exact ⟨0,Nat.zero_le _, .nil _⟩
  | some r =>
    obtain ⟨_,_,x,l,hx,run⟩ := q
    have keep := run.preserve
    obtain ⟨k,hk,path⟩ := run.short_path
    rw [size_oriented, size_oriented] at keep
    rw [size_oriented] at hk
    refine ⟨k,by simp [active]; omega,?_⟩
    cases hr : r.side
    · rw [hr] at path; exact path
    · rw [hr] at path; exact path.flip

/-- The nonnegative terms of the remaining budget, before deducting
the bit length of the active winner. -/
def budget (labels : List Sym) (L : Nat) (e : Eqn) (h : Val) (p : Prev) : Nat :=
  size e * (1 + L) + first p + L + 2 * potential labels (wt h)

theorem finish (tr : FollowPath h e) (q : Quadratic e) (cap : size e ≤ N)
    (cov : Covers labels e) (bound : ∀ x ∈ labels, bits (wt h x) ≤ L)
    (pend : Pending labels p a e) :
    ∃ k c, Path k a ([], []) ∧ k ≤ N * c + size e ∧
      c + lastBits p (wt h) ≤ active p + budget labels L e h p := by
  induction tr using FollowPath.steps generalizing p a with
  | done h =>
    obtain ⟨k, cost, path⟩ := pend.flush cap
    refine ⟨k, active p, path, by omega, ?_⟩
    have last : lastBits p (wt h) ≤ L := by
      cases p with
      | none => exact Nat.zero_le _
      | some r => exact bound r.winner pend.1
    unfold budget
    omega
  | @next h g e f _ _ step good _ ih =>
    have le := step.size_le q
    have smaller := Nat.le_trans le cap
    have nb : ∀ x ∈ labels, bits (wt g x) ≤ L :=
      fun x hx => Nat.le_trans (bits_mono (good.nonincreasing x)) (bound x hx)
    have rest := fun {u b} (r : Pending labels u b f) =>
      ih (step.quadratic q) smaller (cov.step step q) nb r
    by_cases same : size f = size e
    · obtain ⟨m,s,sub⟩ := single_of_good good cov same
      have tax := charge (pend.follows s) sub
      by_cases stay : newRun p m = 0
      · obtain ⟨k,c,path,cost,pay⟩ := rest (pend.extend s stay)
        refine ⟨k,c,path,by omega,?_⟩
        have act : active p = 1 := by
          cases p <;> simp_all only [active, newRun, Nat.one_ne_zero]
        simp only [budget, active, first, lastBits, same] at pay
        unfold budget
        omega
      · obtain ⟨j,hj,old⟩ := pend.flush cap
        obtain ⟨k,c,path,cost,pay⟩ := rest (s.start sub.active)
        refine ⟨j+k,active p+c,old.join path,?_,?_⟩
        · rw [Nat.mul_add]; omega
        · simp only [budget, active, first, lastBits, same] at pay
          unfold budget
          omega
    · obtain ⟨j,hj,old⟩ := pend.flush cap
      obtain ⟨k,c,path,cost,pay⟩ := rest (u := none) (b := f) rfl
      refine ⟨j+(k+1),active p+c,old.join (.cons step path),?_,?_⟩
      · rw [Nat.mul_add]; omega
      · have fall := Nat.mul_le_mul_right (1+L) (show size f + 1 ≤ size e by omega)
        rw [Nat.succ_mul] at fall
        have pot := potential_mono labels good.nonincreasing
        have last : lastBits p (wt h) ≤ L := by
          cases p with
          | none => exact Nat.zero_le _
          | some r => exact bound r.winner pend.1
        simp only [budget, active, first, lastBits] at pay
        unfold budget
        omega

end Bound

theorem occ_of_mem {x : Nat} {u : Word} (h : Sym.var x ∈ u) : 0 < occ x u := by
  induction u with
  | nil => cases h
  | cons a u ih =>
    rcases List.mem_cons.mp h with eq | mem
    · subst a; simp [occ]; omega
    · have hp := ih mem
      rw [occ]; omega

/-- Lemma 7, with an explicit constant, including the empty equation.
Only the variables actually present in the input need short images. -/
theorem accepting_bound {e : Eqn} {h : Val} {L : Nat}
    (q : Quadratic e) (s : Solves h e) (lp : 1 ≤ L)
    (short : ∀ x, 0 < occ x e.1 + occ x e.2 → (h x).length < 2 ^ L) :
    ∃ k, k ≤ 7 * size e ^ 2 * L ∧ Path k e ([], []) := by
  by_cases hz : size e = 0
  · have ee : e = ([], []) := by
      obtain ⟨u,v⟩ := e
      simp [size] at hz
      simp [hz]
    subst e
    exact ⟨0, Nat.zero_le _, .nil _⟩
  let N := size e
  have np : 1 ≤ N := Nat.pos_of_ne_zero hz
  let xs := e.1 ++ e.2
  have hl : xs.length = N := by simp [xs, N, size]
  have b : ∀ x ∈ xs, bits (wt h x) ≤ L := by
    intro x hx
    cases x with
    | con a =>
      have one : bits 1 ≤ 1 := (bits_le_iff 1 1).mpr (by decide)
      exact Nat.le_trans one lp
    | var i =>
      apply (bits_le_iff _ _).mpr
      have pos := occ_of_mem hx
      rw [occ_append] at pos
      exact short i pos
  obtain ⟨k,c,path,cost,pay⟩ := Bound.finish (follow_solution s) q
    (Nat.le_refl N) (initial_cover e) b (p := none) (a := e) rfl
  refine ⟨k,?_,path⟩
  have pot := potential_le b
  rw [hl] at pot
  change k ≤ N * c + N at cost
  change c + 0 ≤ 0 + (N * (1+L) + 1 + L + 2 * potential xs (wt h)) at pay
  have prod := Nat.mul_le_mul (show N + 1 ≤ N + N by omega) (show 1 + L ≤ L + L by omega)
  rw [Nat.add_mul, Nat.one_mul, Nat.add_mul, Nat.mul_add N L L] at prod
  have six : c ≤ 6 * (N * L) := by omega
  have many := Nat.mul_le_mul_left N six
  rw [← Nat.mul_assoc N 6, Nat.mul_comm N 6, Nat.mul_assoc] at many
  have hp : 1 ≤ N * L := Nat.mul_le_mul np lp
  have hn := Nat.mul_le_mul_left N hp
  rw [Nat.mul_one] at hn
  have ans : k ≤ 7 * (N * (N * L)) := by omega
  simpa only [N, Nat.pow_two, Nat.mul_assoc] using ans

end Qwe
