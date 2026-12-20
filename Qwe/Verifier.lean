import Qwe.Semantics
import Qwe.Quadratic

/-!
# Verifying Nielsen paths

The five commands record just the rule and the winning side. The variable
names and the loser are read from the current equation. Malformed inputs
to the original text parser are excluded by the Lean datatypes.
-/
namespace Qwe

/-- The commands correspond to A, B, =, 0 and 1, respectively. -/
inductive Cmd where
  | eraseL | eraseR | cancel | extendL | extendR
  deriving Repr, DecidableEq

/-- One deterministic instruction. An illegal instruction fails immediately. -/
def runCmd : Eqn → Cmd → Option Eqn
  | (.var x :: u, v), .eraseL => some (erase x u, erase x v)
  | (u, .var x :: v), .eraseR => some (erase x u, erase x v)
  | (a :: u, b :: v), .cancel => if a = b then some (u, v) else none
  | (.var x :: u, y :: v), .extendL =>
    if y = .var x then none else some (.var x :: ext x y u, ext x y v)
  | (y :: u, .var x :: v), .extendR =>
    if y = .var x then none else some (ext x y u, .var x :: ext x y v)
  | _, _ => none

theorem runCmd_step {c : Cmd} {e f : Eqn} (h : runCmd e c = some f) : Step e f := by
  unfold runCmd at h
  split at h
  · cases h
    exact .eraseL
  · cases h
    exact .eraseR
  · split at h
    · rename_i eq
      cases eq
      cases h
      exact .cancel
    · contradiction
  · split at h
    · contradiction
    · rename_i ne
      cases h
      exact .extendL ne
  · split at h
    · contradiction
    · rename_i ne
      cases h
      exact .extendR ne
  · contradiction

theorem step_runCmd {e f : Eqn} (h : Step e f) : ∃ c, runCmd e c = some f := by
  cases h with
  | eraseL => exact ⟨.eraseL, rfl⟩
  | eraseR => exact ⟨.eraseR, by simp [runCmd]⟩
  | cancel => exact ⟨.cancel, by simp [runCmd]⟩
  | extendL ne => exact ⟨.extendL, by simp [runCmd, ne]⟩
  | extendR ne => exact ⟨.extendR, by simp [runCmd, ne]⟩

def replay : Eqn → List Cmd → Option Eqn
  | e, [] => some e
  | e, c :: cs => (runCmd e c).bind fun f => replay f cs

/-- Check exactly the supplied path. The separate predicate
    quadraticCheck tests the occurrence restriction on the input. -/
def verify (e : Eqn) (c : List Cmd) : Bool :=
  decide (replay e c = some ([], []))

theorem replay_path {c : List Cmd} {e f : Eqn} (h : replay e c = some f) :
    Path c.length e f := by
  induction c generalizing e with
  | nil =>
    simp [replay] at h
    subst f
    exact .nil e
  | cons a c ih =>
    cases hr : runCmd e a with
    | none => simp [replay, hr] at h
    | some g =>
      simp [replay, hr] at h
      exact .cons (runCmd_step hr) (ih h)

theorem path_iff_replay (k : Nat) (e f : Eqn) :
    Path k e f ↔ ∃ c : List Cmd, c.length = k ∧ replay e c = some f := by
  constructor
  · intro h
    induction h with
    | nil => exact ⟨[], rfl, rfl⟩
    | cons step _ ih =>
      obtain ⟨a, ha⟩ := step_runCmd step
      obtain ⟨c, len, hc⟩ := ih
      exact ⟨a :: c, by simp [len], by simp [replay, ha, hc]⟩
  · rintro ⟨c,rfl,hc⟩
    exact replay_path hc

theorem path_iff_verify (k : Nat) (e : Eqn) :
    Path k e ([], []) ↔ ∃ c : List Cmd, c.length = k ∧ verify e c = true := by
  simpa only [verify, decide_eq_true_eq] using path_iff_replay k e ([], [])

theorem Path.toSteps {k : Nat} {e f : Eqn} (p : Path k e f) : Steps e f := by
  induction p with
  | nil => exact .refl _
  | cons h _ ih => exact .cons h ih

theorem verify_sound {e : Eqn} {c : List Cmd} : verify e c = true → Sat e := by
  intro h
  have p := (path_iff_verify c.length e).mpr ⟨c,rfl,h⟩
  exact (sat_iff_accept e).mpr p.toSteps

theorem sat_iff_verify (e : Eqn) : Sat e ↔ ∃ c, verify e c = true := by
  constructor
  · intro h
    have p := (sat_iff_accept e).mp h
    have len {u v : Eqn} (s : Steps u v) : ∃ k, Path k u v := by
      induction s with
      | refl => exact ⟨0, .nil _⟩
      | cons hs _ ih =>
        obtain ⟨k, hk⟩ := ih
        exact ⟨k+1, .cons hs hk⟩
    obtain ⟨k, hk⟩ := len p
    obtain ⟨c, _, hc⟩ := (path_iff_verify k e).mp hk
    exact ⟨c, hc⟩
  · rintro ⟨c,hc⟩
    exact verify_sound hc

/-- Each accepted prefix leaves another quadratic equation of no greater size. -/
theorem replay_control {e f : Eqn} {c : List Cmd}
    (hq : Quadratic e) (hc : replay e c = some f) : Quadratic f ∧ size f ≤ size e :=
  (replay_path hc).toSteps.control hq

private theorem replay_append (e : Eqn) (l r : List Cmd) :
    replay e (l ++ r) = (replay e l).bind (fun f => replay f r) := by
  induction l generalizing e with
  | nil => rfl
  | cons a l ih =>
    cases h : runCmd e a <;> simp [replay, h, ih]

theorem verify_prefix {e : Eqn} {c : List Cmd} (hq : Quadratic e)
    (hc : verify e c = true) (i : Nat) :
    ∃ f, replay e (c.take i) = some f ∧ Quadratic f ∧ size f ≤ size e ∧
      verify f (c.drop i) = true := by
  have h : replay e (c.take i ++ c.drop i) = some ([],[]) := by
    rw [List.take_append_drop]
    exact of_decide_eq_true hc
  rw [replay_append] at h
  cases hp : replay e (c.take i) with
  | none => simp [hp] at h
  | some f =>
    obtain ⟨q,le⟩ := replay_control hq hp
    exact ⟨f,rfl,q,le,by simpa [verify,hp] using h⟩

private def countTest (e : Eqn) : Sym → Bool
  | .con _ => true
  | .var x => decide (occ x e.1 + occ x e.2 ≤ 2)

/-- Check counts only at variables that occur in either input word. -/
def quadraticCheck (e : Eqn) : Bool :=
  (e.1 ++ e.2).all (countTest e)

private theorem occ_zero_of_missing {i : Nat} {u : Word} (h : Sym.var i ∉ u) :
    occ i u = 0 := by
  induction u with
  | nil => rfl
  | cons a u ih =>
    simp only [List.mem_cons, not_or] at h
    simp [occ, Ne.symm h.1, ih h.2]

theorem quadraticCheck_iff (e : Eqn) : quadraticCheck e = true ↔ Quadratic e := by
  rw [quadraticCheck, List.all_eq_true]
  constructor
  · intro check x
    by_cases hx : Sym.var x ∈ e.1 ++ e.2
    · exact of_decide_eq_true (check (.var x) hx)
    · rw [← occ_append, occ_zero_of_missing hx]
      decide
  · intro h a _
    cases a with
    | con => rfl
    | var x => exact decide_eq_true (h x)

def check (e : Eqn) (c : List Cmd) := quadraticCheck e && verify e c

theorem check_spec (e : Eqn) :
    (∃ c, check e c = true) ↔ Quadratic e ∧ Sat e := by
  simp only [check, Bool.and_eq_true, quadraticCheck_iff, sat_iff_verify]
  exact ⟨fun ⟨c,h,hc⟩ => ⟨h,c,hc⟩, fun ⟨h,c,hc⟩ => ⟨c,h,hc⟩⟩

/-- Section 2.3. Letter c denotes the constant with positive index c in
    the encoding of the example. Variables X and Y have indices 1 and 2. -/
def sample : Eqn :=
  ([.con 1, .con 1, .con 2, .var 1, .var 1], [.var 2, .con 2, .var 2])

/-- 11B=0A= -/
def samplePath : List Cmd :=
  [.extendR, .extendR, .eraseR, .cancel, .extendL, .eraseL, .cancel]

theorem seven_step_example : samplePath.length = 7 ∧ check sample samplePath = true := by
  decide

theorem sample_is_sat : Sat sample :=
  (check_spec sample).mp ⟨samplePath, seven_step_example.2⟩ |>.2

theorem check_spec_over {A : List Nat} {e : Eqn} (ha : AlphabetOn A e) :
    (∃ c, check e c = true) ↔ Quadratic e ∧ SatOver A e := by
  rw [check_spec, satOver_iff_sat ha]

/-! ### A symbol-scan cost model

We charge one unit for each outer symbol inspected by the quadraticity
check, plus one per position scanned by its occurrence counters. A command
costs one unit for dispatch, plus one per input symbol in its two
substitution scans if it performs a substitution. The terminal test costs
one unit. This measures visits to list elements, not the running time of a
particular implementation of natural-number equality, memory allocation
or the text parser. Failed certificates are covered by the bound as well.
-/

private def initialScans (e : Eqn) : List Sym → Nat
  | [] => 0
  | a :: u =>
    let charge := match a with
      | .con _ => 1
      | .var _ => 1 + size e
    charge + if countTest e a then initialScans e u else 0

private theorem initialScans_le (e : Eqn) (u : Word) :
    initialScans e u ≤ u.length * (size e + 1) := by
  induction u with
  | nil => simp [initialScans]
  | cons a u ih =>
    rw [List.length_cons, Nat.succ_mul]
    cases a <;> simp only [initialScans] <;> split <;> omega

private def substScans (e : Eqn) : Cmd → Nat
  | .eraseL | .eraseR => size e - 1
  | .cancel => 0
  | .extendL | .extendR => size e - 2

def replayScans : Eqn → List Cmd → Nat
  | _, [] => 1
  | e, a :: u =>
    match runCmd e a with
    | none => 1
    | some f => 1 + substScans e a + replayScans f u

theorem replayScans_le {e : Eqn} (hq : Quadratic e) (c : List Cmd) :
    replayScans e c ≤ c.length * (size e + 1) + 1 := by
  induction c generalizing e with
  | nil => simp [replayScans]
  | cons a u ih =>
    rw [List.length_cons, Nat.succ_mul]
    cases hx : runCmd e a with
    | none => simp only [replayScans, hx]; omega
    | some f =>
      have st := runCmd_step hx
      have tail := ih (st.quadratic hq)
      have mono := Nat.mul_le_mul_left u.length (Nat.add_le_add_right (st.size_le hq) 1)
      have charge : substScans e a ≤ size e := by
        cases a <;> simp only [substScans] <;> omega
      simp only [replayScans, hx]
      omega

def checkScans (e : Eqn) (c : List Cmd) : Nat :=
  initialScans e (e.1 ++ e.2) + if quadraticCheck e then replayScans e c else 0

theorem checkScans_le (e : Eqn) (c : List Cmd) :
    checkScans e c ≤ (size e + c.length) * (size e + 1) + 1 := by
  have init := initialScans_le e (e.1 ++ e.2)
  rw [List.length_append] at init
  change initialScans e (e.1 ++ e.2) ≤ size e * (size e + 1) at init
  rw [checkScans, Nat.add_mul]
  split
  · rename_i h
    have replayBound := replayScans_le ((quadraticCheck_iff e).mp h) c
    omega
  · omega

/-- One-pass instrumented version of the occurrence check. -/
private def countWithCost (e : Eqn) : List Sym → Bool × Nat
  | [] => (true, 0)
  | a :: u =>
    let charge := match a with
      | .con _ => 1
      | .var _ => 1 + size e
    if countTest e a then
      let r := countWithCost e u
      (r.1, charge + r.2)
    else (false, charge)

private theorem countWithCost_eq (e : Eqn) (xs : List Sym) :
    countWithCost e xs = (xs.all (countTest e), initialScans e xs) := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    cases h : countTest e a <;> simp [countWithCost, initialScans, h, ih]

private def replayWithCost : Eqn → List Cmd → Bool × Nat
  | e, [] => (decide (e = ([], [])), 1)
  | e, a :: u =>
    match runCmd e a with
    | none => (false, 1)
    | some f =>
      let r := replayWithCost f u
      (r.1, 1 + substScans e a + r.2)

private theorem replayWithCost_eq (e : Eqn) (c : List Cmd) :
    replayWithCost e c = (verify e c, replayScans e c) := by
  induction c generalizing e with
  | nil => simp [replayWithCost, verify, replay, replayScans]
  | cons a u ih =>
    cases h : runCmd e a <;> simp [replayWithCost, replay, replayScans, h, ih, verify]

/-- The instrumented checker performs the same tests, with short-circuiting,
    and returns the Boolean answer together with its symbol-scan cost. -/
def checkWithCost (e : Eqn) (c : List Cmd) : Bool × Nat :=
  let q := countWithCost e (e.1 ++ e.2)
  if q.1 then
    let r := replayWithCost e c
    (r.1, q.2 + r.2)
  else (false, q.2)

theorem checkWithCost_eq (e : Eqn) (c : List Cmd) :
    checkWithCost e c = (check e c, checkScans e c) := by
  unfold checkWithCost
  rw [countWithCost_eq]
  unfold check checkScans quadraticCheck
  cases h : (e.1 ++ e.2).all (countTest e) <;> simp [replayWithCost_eq]

theorem checkWithCost_bound (e : Eqn) (c : List Cmd) :
    (checkWithCost e c).1 = check e c ∧
    (checkWithCost e c).2 ≤ (size e + c.length) * (size e + 1) + 1 := by
  rw [checkWithCost_eq]
  exact ⟨rfl, checkScans_le e c⟩

private theorem subst_source {a : Sym} {x : Nat} {t w : Word} (h : a ∈ subst x t w) :
    a ∈ t ∨ a ∈ w := by
  obtain ⟨b, hb, ha⟩ := List.mem_flatMap.mp h
  by_cases hbx : b = .var x
  · exact Or.inl (by simpa [hbx] using ha)
  · have eq : a = b := by simpa [hbx] using ha
    exact Or.inr (eq.symm ▸ hb)

/-- The symbol cost model never needs to introduce a new letter or variable
    identifier. This property even holds without the occurrence restriction. -/
theorem Step.symbols {e f : Eqn} (st : Step e f) :
    ∀ a, a ∈ f.1 ++ f.2 → a ∈ e.1 ++ e.2 := by
  intro a ha
  cases st <;>
    simp only [List.mem_append, List.mem_cons, erase, ext] at ha ⊢ <;>
    grind [→ subst_source]

theorem replay_symbols {e f : Eqn} {c : List Cmd} (hc : replay e c = some f) :
    ∀ a, a ∈ f.1 ++ f.2 → a ∈ e.1 ++ e.2 := by
  have p := (replay_path hc).toSteps
  clear hc
  induction p with
  | refl => exact fun _ h => h
  | cons st _ ih => exact fun a h => st.symbols a (ih a h)

end Qwe
