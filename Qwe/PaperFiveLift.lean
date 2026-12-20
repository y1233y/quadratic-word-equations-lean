import Qwe.PaperExchangeOverlap
import Qwe.PaperExchangeResults

/-! Appendix A.2. Read the winning words on six or seven names as
lifts of five-name exchanges. At every projected move check the entire
restored point matching and exit, with the same deleted pairs J in both
directions. -/
namespace Qwe.PaperExchange.FiveLift

structure View where
  full : Board
  five : Board
  order : Nat
  hidden : Nat

/-- Restore both the variable matching and the exit, in the original
numbering of the points. -/
def View.restore (d : View) (s : Nat) :=
  16 * (d.hidden ||| Overlap.liftMatching d.order (hi s) 10) + atPt d.order (lo s)

/-- A single winner on five names must be repeated until the specified
restored state is reached. The test permits at most one additional win
for each omitted pair. -/
def hit (c : Board) (b : Bool) (goal : Nat) : Nat → Nat → List Bool → Option (List Bool)
  | 0, _, _ => none
  | _+1, _, [] => none
  | n+1, x, j::bs =>
    if b ≠ j then none else
    let y := move c x b
    if y = 0 then none else if y = goal then some bs else hit c b goal n y bs

def follow (d : View) (target : Nat) : Nat → Nat → List Bool → Bool
  | _, x, [] => x == target
  | 0, _, _::_ => false
  | n+1, x, b::bs =>
    let y := move d.five x b
    y != 0 && match hit d.full b (d.restore y) (d.full.n - 4) (d.restore x) (b::bs) with
    | none => false
    | some rest => follow d target n y rest

/-- A transcript decomposed into nonempty blocks. The same J is restored
after each individual projected move, including the last one. -/
inductive Lifted (d : View) : Nat → Nat → List Bool → Prop
  | stop (x) : Lifted d x x []
  | step {x y z k bs} (b : Bool) : move d.five x b = y → y ≠ 0 →
      0 < k → k ≤ d.full.n - 4 →
      replay d.full (d.restore x) (List.replicate k b) = d.restore y →
      d.restore y ≠ 0 → Lifted d y z bs → Lifted d x z (List.replicate k b ++ bs)

variable {c : Board} {d : View} {b : Bool} {n x y z : Nat} {bs cs : List Bool}

private theorem matched (h : hit c b y n x bs = some cs) :
    ∃ k, 0 < k ∧ k ≤ n ∧ bs = List.replicate k b ++ cs ∧
      replay c x (List.replicate k b) = y ∧ y ≠ 0 := by
  induction n generalizing x bs with
  | zero => contradiction
  | succ n ih =>
    cases bs with
    | nil => contradiction
    | cons j bs =>
      by_cases e : b = j
      · subst j
        by_cases bad : move c x b = 0
        · simp [hit,bad] at h
        by_cases eq : move c x b = y
        · subst y
          simp [hit,bad] at h
          subst cs
          exact ⟨1,by omega,by omega,rfl,by simp [replay,bad],bad⟩
        simp only [hit,ne_eq,not_true_eq_false,ite_false,ite_eq_right bad,ite_eq_right eq] at h
        obtain ⟨k,lo,hi,rfl,r,ne⟩ := ih h
        exact ⟨k+1,by omega,by omega,by simp [List.replicate_succ],
          by rw [List.replicate_succ,replay,ite_eq_right bad,r],ne⟩
      simp [hit,e] at h

theorem decompose (h : follow d z n x bs = true) : Lifted d x z bs := by
  induction n generalizing x bs with
  | zero =>
    cases bs with
    | nil => rw [follow,beq_iff_eq] at h; subst z; exact .stop _
    | cons => contradiction
  | succ n ih =>
    cases bs with
    | nil => rw [follow,beq_iff_eq] at h; subst z; exact .stop _
    | cons b bs =>
      rw [follow,Bool.and_eq_true,bne_iff_ne] at h
      obtain ⟨nz,h⟩ := h
      split at h
      · contradiction
      · rename_i rest hitEq
        obtain ⟨k,lo,hi,eq,r,ne⟩ := matched hitEq
        rw [eq]
        exact .step b rfl nz lo hi r ne (ih h)

private theorem concat (first : replay c x bs = y) (ne : y ≠ 0)
    (last : replay c y cs = z) : replay c x (bs ++ cs) = z := by
  induction bs generalizing x with
  | nil => change x = y at first; subst y; exact last
  | cons b bs ih =>
    simp only [List.cons_append,replay] at first ⊢
    split at first
    · exact False.elim (ne first.symm)
    · rw [ite_eq_right (by assumption)]
      exact ih first

/-- Recover the directed five-name path and replay exactly its lifted
word in the original diagram. -/
theorem Lifted.paths (w : Lifted d x z bs) :
    Path d.five x z ∧ replay d.full (d.restore x) bs = d.restore z := by
  induction w with
  | stop => exact ⟨.refl _,rfl⟩
  | step b mv ok _ _ p ne _ ih => exact ⟨.cons b mv ok ih.1,concat p ne ih.2⟩

def chart (c : Board) (j : Pairs) : View :=
  let v := fiveView c j
  ⟨c,board 5 v.1,pack v.2,joins j⟩

def localState (c : Board) (j : Pairs) (e : Nat) : Nat :=
  extension (chart c j).five [localEdge (fiveView c j).2 e]

def testPair (c : Board) (u v : Pairs) (e f : Nat) (legs : List Bool × List Bool) :=
  let j := u.erase e
  let d := chart c j
  let x := localState c j e
  let y := localState c j f
  u.contains e && v.contains f && (incidence c u e).2 != 0 &&
    (incidence c v f).2 != 0 && j == v.erase f &&
    d.restore x == extension c u && d.restore y == extension c v &&
    follow d y legs.1.length x legs.1 && follow d x legs.2.length y legs.2

def test (c : Board) (u v : Pairs) (legs : List Bool × List Bool) :=
  testPair c u v ((u.find? (fun e => !v.contains e)).getD 0)
    ((v.find? (fun f => !u.contains f)).getD 0) legs

variable {u v : Pairs} {e f : Nat} {legs : List Bool × List Bool}

/-- Use the five-name component theorem on the projected path. The
two deleted sets are compared literally, but equality of class labels
is a consequence of the replay, not a premise of the checker. -/
theorem same_class {k i j : Nat} (left : fiveClass k i ≠ 0) (right : fiveClass k j ≠ 0)
    (path : Path (board 5 k) (extension (board 5 k) [i]) (extension (board 5 k) [j])) :
    fiveClass k i = fiveClass k j := by
  have same (g : Five) (mem : g ∈ small) (a : g.label i ≠ 0) (b : g.label j ≠ 0)
      (p : g.Access i j) : g.label i = g.label j :=
    (Five.component (verified mem) (supported mem a) (supported mem b)).mp p
  unfold fiveClass at left
  split at left
  · subst k
    exact same five2 (by simp [small]) left right path
  split at left
  · subst k
    exact same five3 (by simp [small]) left right path
  split at left
  · subst k
    exact same five4 (by simp [small]) left right path
  split at left
  · subst k
    exact same five5 (by simp [small]) left right path
  exact False.elim (left rfl)

theorem pair_sound (ok : testPair c u v e f legs = true) :
    replay c (extension c u) legs.1 = extension c v ∧
    replay c (extension c v) legs.2 = extension c u ∧ Adj c u v := by
  simp only [testPair,Bool.and_eq_true,beq_iff_eq,List.contains_iff_mem,bne_iff_ne] at ok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨he,hf⟩,nz⟩,nz'⟩,del⟩,a⟩,b⟩,out⟩,back⟩ := ok
  obtain ⟨projected,p⟩ := (decompose out).paths
  have eq : incidence c u e = incidence c v f := by
    simp only [incidence,←del] at nz nz' ⊢
    exact Prod.ext rfl (same_class nz nz' projected)
  have q := (decompose back).paths.2
  rw [a,b] at p q
  refine ⟨p,q,incidence c u e,List.mem_filter.mpr ⟨List.mem_map_of_mem he,bne_iff_ne.mpr nz⟩,
    List.mem_filter.mpr ⟨?_,bne_iff_ne.mpr nz⟩⟩
  exact List.mem_map.mpr ⟨f,hf,eq.symm⟩

theorem sound (ok : test c u v legs = true) :
    replay c (extension c u) legs.1 = extension c v ∧
    replay c (extension c v) legs.2 = extension c u ∧ Adj c u v :=
  pair_sound ok

end Qwe.PaperExchange.FiveLift
