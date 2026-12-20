import Std
/-! §6.3. A chord diagram in the order in which the expanded cycle
is read. Positions are natural numbers. Unused positions allow restriction
to any principal submatrix without renumbering the remaining crossings. -/
namespace Qwe.Chords

structure Diagram (n : Nat) where
  lo : Fin n → Nat
  hi : Fin n → Nat
  same : Fin n → Bool
  ordered : ∀ e, lo e < hi e
  disjoint : ∀ e f, e ≠ f → ∀ i, (i = lo e ∨ i = hi e) → ¬ (i = lo f ∨ i = hi f)

variable {n : Nat}
abbrev Bits (n : Nat) := Fin n → Bool

def parity {α : Type} (l : List α) (v : α → Bool) : Bool :=
  match l with
  | [] => false
  | x::xs => v x ^^ parity xs v

private theorem merge {α : Type} (l : List α) (f g : α → Bool) :
    parity l (fun i => f i ^^ g i) = (parity l f ^^ parity l g) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [parity,ih,parity,parity]
    rw [Bool.xor_assoc,Bool.xor_left_comm (g a),Bool.xor_assoc]

private theorem empty {α : Type} (l : List α) (f : α → Bool) (eq : ∀ a ∈ l, f a = false) :
    parity l f = false := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [parity,eq a (by simp),ih (fun i h => eq i (by simp [h]))]; rfl

private theorem single (e : Fin n) (v : Bits n) (only : ∀ f, e ≠ f → v f = false) :
    parity (List.finRange n) v = v e := by
  suffices ∀ l : List (Fin n), l.Nodup → e ∈ l → parity l v = v e from
    this _ (List.nodup_finRange _) (List.mem_finRange _)
  intro l
  induction l with
  | nil => simp
  | cons a l ih =>
    intro nd mem
    obtain ⟨fresh,tail⟩ := List.nodup_cons.mp nd
    rw [parity]
    rcases List.mem_cons.mp mem with rfl|h
    · rw [empty l v (fun i hi => only i (fun he => fresh (he.symm ▸ hi)))]
      simp
    · rw [only a (fun he => fresh (he ▸ h)), ih tail h]
      simp

namespace Diagram
variable (D : Diagram n)

def hits (e : Fin n) (i : Nat) := i = D.lo e ∨ i = D.hi e
def active (e : Fin n) (i : Nat) := decide (D.lo e < i ∧ i ≤ D.hi e)
def crosses (e f : Fin n) : Bool := D.active f (D.lo e) ^^ D.active f (D.hi e)
def H (e f : Fin n) : Bool := if e = f then D.same e else D.crosses e f
def dot (x : Bits n) (e : Fin n) :=
  parity (List.finRange n) (fun f => D.H e f && x f)
def Kernel (x : Bits n) : Prop := ∀ e, D.dot x e = false

theorem alternating {e f : Fin n} (ne : e ≠ f) : D.H e f = true ↔
    (D.lo f < D.lo e ∧ D.lo e < D.hi f ∧ D.hi f < D.hi e) ∨
    (D.lo e < D.lo f ∧ D.lo f < D.hi e ∧ D.hi e < D.hi f) := by
  have a := D.ordered e
  have b := D.ordered f
  have l := D.disjoint e f ne (D.lo e) (.inl rfl)
  have r := D.disjoint e f ne (D.hi e) (.inr rfl)
  have xor (a b : Bool) : (a ^^ b) = true ↔ (a = true ∧ ¬ b = true) ∨ (¬ a = true ∧ b = true) := by
    cases a <;> cases b <;> decide
  simp only [H,ite_eq_right ne,crosses,active,xor,decide_eq_true_eq]
  omega

theorem symmetric (e f : Fin n) : D.H e f = D.H f e := by
  by_cases h : e = f
  · rw [h]
  · exact Bool.eq_iff_iff.mpr ((D.alternating h).trans
      (or_comm.trans (D.alternating (Ne.symm h)).symm))

def shade (x : Bits n) (a : Bool) (i : Nat) : Bool :=
  a ^^ parity (List.finRange n) (fun e => D.active e i && x e)

def jump (c : Nat → Bool) (e : Fin n) := c (D.lo e) ^^ c (D.lo e + 1)

/-- At the two visits, the endpoint values agree in order (same)
or in reverse order (opposite). Non-crossing positions do not change
the value. -/
structure Coloring (c : Nat → Bool) : Prop where
  quiet : ∀ i, (∀ e, ¬ D.hits e i) → c (i+1) = c i
  links : ∀ e,
    (c (D.hi e), c (D.hi e + 1)) =
      if D.same e then (c (D.lo e), c (D.lo e + 1))
      else (c (D.lo e + 1), c (D.lo e))

variable (x : Bits n) (a : Bool)

theorem shade_start : D.shade x a 0 = a := by
  rw [shade,empty _ _ (by intro i _; simp [active])]
  simp

theorem closes (i : Nat) (last : ∀ e, D.hi e < i) : D.shade x a i = a := by
  rw [shade,empty _ _ (by intro e _; simp [active,Nat.not_le_of_gt (last e)])]
  simp

private theorem diff (i j : Nat) :
    (D.shade x a i ^^ D.shade x a j) =
    parity (List.finRange n) (fun e => (D.active e i ^^ D.active e j) && x e) := by
  have factor (b c d : Bool) : ((b ^^ c) && d) = ((b && d) ^^ (c && d)) := by
    cases b <;> cases c <;> cases d <;> decide
  simp only [shade,factor,merge]
  rw [Bool.xor_assoc,Bool.xor_left_comm _ a,←Bool.xor_assoc]; simp

private theorem no_change {i : Nat} {e : Fin n} (h : ¬D.hits e i) :
    (D.active e i ^^ D.active e (i+1)) = false := by
  unfold hits at h
  have eq : D.active e i = D.active e (i+1) := by
    apply Bool.eq_iff_iff.mpr
    simp only [active,decide_eq_true_eq]
    omega
  simp [eq]

theorem quiet {i : Nat} (h : ∀ e, ¬D.hits e i) :
    D.shade x a (i+1) = D.shade x a i := by
  have hh := D.diff x a i (i+1)
  rw [empty _ _ (by intro e _; simp [D.no_change (h e)])] at hh
  revert hh
  cases D.shade x a i <;> cases D.shade x a (i+1) <;> decide

theorem flips {i : Nat} {e : Fin n} (h : D.hits e i) :
    (D.shade x a i ^^ D.shade x a (i+1)) = x e := by
  rw [D.diff,single e _ (by
    intro f ne
    simp [D.no_change (show ¬D.hits f i from D.disjoint e f ne i h)])]
  have le := D.ordered e
  rcases h with rfl|rfl <;>
    simp [active,le,Nat.le_of_lt le,Nat.succ_le_of_lt le,Nat.lt_succ_of_lt le]

theorem equation (e : Fin n) :
    ((D.shade x a (D.lo e) ^^ D.shade x a (D.hi e)) ^^ D.dot x e) =
      (if D.same e then false else x e) := by
  rw [diff,dot,←merge,single e _ (by
    intro f ne
    simp [H,ne,crosses])]
  have le := D.ordered e
  simp only [H,active]
  cases D.same e <;> simp [le]

private theorem visit (p q r s x d b : Bool)
    (a1 : (p ^^ q) = x) (a2 : (r ^^ s) = x)
    (eq : ((p ^^ r) ^^ d) = if b then false else x) :
    (r,s) = (if b then (p,q) else (q,p)) ↔ d = false := by
  revert a1 a2 eq
  revert p q r s x d b
  decide

theorem coloring : D.Coloring (D.shade x a) ↔ D.Kernel x := by
  have link := fun e => visit _ _ _ _ _ _ _ (D.flips x a (e := e) (.inl rfl))
    (D.flips x a (e := e) (.inr rfl)) (D.equation x a e)
  exact ⟨fun h e => (link e).mp (h.links e),fun h =>
    ⟨fun _ z => D.quiet x a z,fun e => (link e).mpr (h e)⟩⟩

theorem recover {c : Nat → Bool} (h : D.Coloring c) :
    D.shade (D.jump c) (c 0) = c := by
  funext i
  induction i with
  | zero => exact D.shade_start _ _
  | succ i ih =>
    by_cases used : ∃ e, D.hits e i
    · obtain ⟨e,he⟩ := used
      have change := D.flips (D.jump c) (c 0) he
      have real : (c i ^^ c (i+1)) = D.jump c e := by
        rcases he with rfl|rfl
        · rfl
        · have hl := h.links e
          split at hl
          · rw [(Prod.mk.inj hl).1,(Prod.mk.inj hl).2]; rfl
          · rw [(Prod.mk.inj hl).1,(Prod.mk.inj hl).2,Bool.xor_comm]; rfl
      rw [ih,←real] at change
      exact (show ∀ b u v : Bool, (b ^^ u) = (b ^^ v) → u = v by decide) _ _ _ change
    · have free : ∀ e, ¬ D.hits e i := fun e hh => used ⟨e,hh⟩
      rw [D.quiet _ _ free,h.quiet i free,ih]

/-- Explicit inverse to reading the starting bit and the change at
every chord. In particular each kernel vector gives two colorings. -/
theorem unshade : D.jump (D.shade x a) = x ∧ D.shade x a 0 = a :=
  ⟨funext fun e => D.flips x a (e := e) (.inl rfl),D.shade_start x a⟩

end Diagram
end Qwe.Chords
