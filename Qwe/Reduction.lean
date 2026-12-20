import Qwe.Accepting
import Qwe.Systems
import Qwe.Verifier

/-! Dependencies of the polynomial certificate bound.
BoundaryReduction and BalancedBound are explicit premises, not axioms. -/
namespace Qwe

/-- Lemma 5. Every solution of the selected signed system must give
back an unsigned solution, even though its choice can use a solution. -/
def BoundaryReduction : Prop :=
  ∀ s : System, sysQuad s → (∃ h, sysSolves h s) →
    ∃ t : Signed.Sys, Signed.Balanced t ∧ Signed.size t ≤ 3 * sysSize s ∧
      (∃ g, Signed.Solves g t) ∧
      ∀ g, Signed.Solves g t →
        ∃ h, sysSolves h s ∧ common h s ≤ Signed.H g t + sysSize s

/-- Lemma 6, with a uniform constant and a specified exponent. -/
def BalancedBound (C p : Nat) : Prop :=
  ∀ t : Signed.Sys, Signed.Balanced t → (∃ g, Signed.Solves g t) →
    ∃ g, Signed.Solves g t ∧ Signed.H g t ≤ 2 ^ (C * Signed.size t ^ p)

/-- The system bounds in Theorems 1 and 40. -/
def SystemBound (C p : Nat) : Prop :=
  ∀ s : System, sysQuad s → (∃ h, sysSolves h s) →
    ∃ h, sysSolves h s ∧ common h s ≤ 2 ^ (C * sysSize s ^ p)

private theorem absorb (k n : Nat) : 2^k + n ≤ 2^(k+n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [← Nat.add_assoc k, Nat.pow_succ]
    have : 0 < 2^(k+n) := Nat.pow_pos (by decide)
    omega

theorem systems_of_balanced {C p : Nat} (hp : 1 ≤ p)
    (dual : BoundaryReduction) (short : BalancedBound C p) :
    SystemBound (C * 3^p + 1) p := by
  intro s q sat
  obtain ⟨t, bal, sz, sol, restore⟩ := dual s q sat
  obtain ⟨g, hg, cost⟩ := short t bal sol
  obtain ⟨h, hs, back⟩ := restore g hg
  refine ⟨h, hs, Nat.le_trans back ?_⟩
  have a := Nat.mul_le_mul_left C (Nat.pow_le_pow_left sz p)
  rw [Nat.mul_pow, ← Nat.mul_assoc] at a
  have b := Nat.le_self_pow (show p ≠ 0 by omega) (sysSize s)
  refine Nat.le_trans (Nat.add_le_add_right cost _) (Nat.le_trans (absorb _ _) ?_)
  apply Nat.pow_le_pow_right (by decide)
  rw [Nat.add_mul, Nat.one_mul]
  exact Nat.add_le_add a b

theorem image_le_eval (h : Val) (x : Nat) (u : Word) (pos : 0 < occ x u) :
    (h x).length ≤ (eval h u).length := by
  induction u with
  | nil => simp [occ] at pos
  | cons a u ih =>
    change _ ≤ (image h a ++ eval h u).length
    rw [List.length_append]
    by_cases ha : a = .var x
    · subst a; simp [image]
    · simp only [occ,ite_eq_right ha,Nat.zero_add] at pos
      have := ih pos
      omega

theorem image_le_common {h : Val} {e : Eqn} (s : Solves h e) (x : Nat)
    (mem : 0 < occ x e.1 + occ x e.2) : (h x).length ≤ (eval h e.1).length := by
  by_cases pos : 0 < occ x e.1
  · exact image_le_eval h x _ pos
  · rw [show eval h e.1 = eval h e.2 from s]
    exact image_le_eval h x _ (by omega)

def AcceptBound (C p : Nat) : Prop :=
  ∀ e, Quadratic e → Sat e → ∃ k, k ≤ C * size e ^ p ∧ Path k e ([],[])

theorem accept_of_systems {C p : Nat} (short : SystemBound C p) :
    AcceptBound (7 * (C * 2^p + 1)) (p+2) := by
  rintro e q ⟨h,sol⟩
  by_cases hz : size e = 0
  · have ee : e = ([],[]) := by
      obtain ⟨u,v⟩ := e
      simp [size] at hz
      simp [hz]
    subst e
    exact ⟨0,Nat.zero_le _, .nil _⟩
  have single : sysQuad [e] := by
    intro i
    simpa [sysOcc] using q i
  obtain ⟨g,sg,b⟩ := short [e] single ⟨h,by simp [sysSolves,sol]⟩
  have gs := sg e (by simp)
  simp only [common,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero] at b
  let L := C * sysSize [e] ^ p + 1
  have ll : (eval g e.1).length < 2^L := by
    unfold L
    rw [Nat.pow_succ]
    have : 0 < 2 ^ (C * sysSize [e] ^ p) := Nat.pow_pos (by decide)
    omega
  obtain ⟨k,hk,path⟩ := accepting_bound q gs (L := L) (Nat.succ_pos _)
    (fun x hx => Nat.lt_of_le_of_lt (image_le_common gs x hx) ll)
  have one : 1 ≤ size e ^ p := Nat.pow_pos (Nat.pos_of_ne_zero hz)
  have sz : sysSize [e] ≤ 2 * size e := by simp [sysSize]; omega
  have cap : L ≤ (C * 2^p + 1) * size e ^ p := by
    have a := Nat.mul_le_mul_left C (Nat.pow_le_pow_left sz p)
    rw [Nat.mul_pow, ← Nat.mul_assoc] at a
    rw [Nat.add_mul, Nat.one_mul]
    exact Nat.add_le_add a one
  refine ⟨k, Nat.le_trans hk ?_,path⟩
  have more := Nat.mul_le_mul_left (7 * size e ^ 2) cap
  rw [Nat.pow_add]
  exact Nat.le_trans more (by apply Nat.le_of_eq; ac_rfl)

/-- A polynomial certificate statement for the implemented five-command
verifier. Its cost component counts scanned symbols, not Turing steps. -/
def CertificateBound (C p : Nat) : Prop :=
  ∀ (A : List Nat) (e : Eqn), AlphabetOn A e →
    (Quadratic e ∧ SatOver A e ↔
      ∃ c : List Cmd, c.length ≤ C * size e ^ p ∧
        (checkWithCost e c).1 = true ∧
        (checkWithCost e c).2 ≤ (size e + C * size e ^ p) * (size e + 1) + 1)

theorem certificates_of_accept {C p : Nat} (short : AcceptBound C p) :
    CertificateBound C p := by
  intro A e ha
  constructor
  · rintro ⟨hq,hs⟩
    obtain ⟨k,len,pa⟩ := short e hq ((satOver_iff_sat ha).mp hs)
    obtain ⟨c,hc,ok⟩ := (path_iff_verify k e).mp pa
    have cc : c.length ≤ C * size e ^ p := hc ▸ len
    obtain ⟨same,cost⟩ := checkWithCost_bound e c
    refine ⟨c, cc, ?_, Nat.le_trans cost ?_⟩
    · rw [same, check, Bool.and_eq_true, quadraticCheck_iff]
      exact ⟨hq,ok⟩
    · exact Nat.add_le_add_right (Nat.mul_le_mul_right _ (Nat.add_le_add_left cc _)) _
  · rintro ⟨c,_,ok,_⟩
    rw [(checkWithCost_bound e c).1] at ok
    exact (check_spec_over ha).mp ⟨c,ok⟩

theorem certificate_reduction {C p : Nat} (hp : 1 ≤ p)
    (dual : BoundaryReduction) (short : BalancedBound C p) :
    CertificateBound (7 * ((C * 3^p + 1) * 2^p + 1)) (p+2) :=
  certificates_of_accept (accept_of_systems (systems_of_balanced hp dual short))

theorem main_certificate_reduction {C : Nat} (dual : BoundaryReduction)
    (short : BalancedBound C 13) : ∃ K, CertificateBound K 15 :=
  ⟨_, certificate_reduction (by decide) dual short⟩

theorem appendix_certificate_reduction {C : Nat} (dual : BoundaryReduction)
    (short : BalancedBound C 4) : ∃ K, CertificateBound K 6 :=
  ⟨_, certificate_reduction (by decide) dual short⟩

end Qwe
