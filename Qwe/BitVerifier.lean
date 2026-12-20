import Qwe.BitReplay
import Qwe.Reduction

/-! # A total verifier on raw bit strings

Its time bound holds on **every** pair of bit strings. The witness-length
bound is the only part requiring the short-path result. The model counts
recursive clauses over constructor cells with sharing (including the
parser and identifier traversals), not Lean evaluator instructions or
the transitions of a compiled single-tape Turing machine.
-/
namespace Qwe.Bit

def Language (s : Stream) :=
  ∃ k e, s = input k e ∧ ValidInput k e ∧ SatOver (List.range k) e

theorem language_input (k : Nat) (e : Eqn) :
    Language (input k e) ↔ ValidInput k e ∧ SatOver (List.range k) e := by
  constructor
  · rintro ⟨l,f,eq,good,sat⟩
    have a := (parse_iff _ _ _).mpr eq
    rw [(parse_iff _ k e).mpr rfl] at a
    cases a
    exact ⟨good,sat⟩
  · rintro ⟨ok,sat⟩
    exact ⟨k,e,rfl,ok,sat⟩

/-- Explicit finite-alphabet check, occurrence check and replay. -/
def verifyPair (k : Nat) (e : Eqn) (cs : List Cmd) : Bool × Nat :=
  let r := inspect k e
  if r.1 then
    let p := execute e cs
    (p.1,1 + r.2 + p.2)
  else (false,1+r.2)

theorem pair_iff (k : Nat) (e : Eqn) (cs : List Cmd) :
    (verifyPair k e cs).1 = true ↔ ValidInput k e ∧ verify e cs = true := by
  unfold verifyPair
  simp only [←inspect_iff]
  split <;> simp_all [execute_eq]

def replayLimit (N M : Nat) := 1 + inspectLimit N + (M*(stepLimit N+1)+1)

theorem pair_bound (k : Nat) (e : Eqn) (cs : List Cmd) :
    (verifyPair k e cs).2 ≤ replayLimit (input k e).length (certificate cs).length := by
  obtain ⟨lim,width⟩ := input_bound k e
  have len : size e ≤ (input k e).length := by omega
  have chk := inspect_bound k e _ len width
  have mul := Nat.mul_le_mul_right (stepLimit (input k e).length + 1)
    (show cs.length ≤ (certificate cs).length by rw [cert_length]; omega)
  unfold verifyPair replayLimit
  dsimp only
  split
  · next yes =>
      have q := ((inspect_iff _ _).mp yes).2.2
      have b := execute_bound _ cs _ len width q
      omega
  · omega

/-- The Boolean computation does not use the time annotations. -/
def machine (s p : Stream) : Bool × Nat :=
  let read := parseTime s + certTime p + 1
  match parse s, readCert p with
  | some (k,e), some cs =>
    let r := verifyPair k e cs
    (r.1,read + r.2)
  | _,_ => (false,read)

/-- A bivariate polynomial of total degree three in the two bit lengths. -/
def timeLimit (N M : Nat) := parseLimit N + (M+1) + 1 + replayLimit N M

theorem machine_time (s p : Stream) :
    (machine s p).2 ≤ timeLimit s.length p.length := by
  have rd := parseTime_le s
  have cr := certTime_le p
  unfold machine timeLimit
  dsimp only
  split
  · next k e cs y z =>
      have b := pair_bound k e cs
      rw [←(parse_iff _ _ _).mp y,←cert_sound z] at b
      omega
  · omega

theorem machine_iff (s p : Stream) :
    (machine s p).1 = true ↔ ∃ k e cs,
      s = input k e ∧ p = certificate cs ∧ ValidInput k e ∧ verify e cs = true := by
  constructor
  · unfold machine
    dsimp only
    split
    · next k e cs y z =>
        exact fun h => ⟨k,e,cs,(parse_iff _ _ _).mp y,cert_sound z,(pair_iff _ _ _).mp h⟩
    · simp
  · rintro ⟨k,e,cs,rfl,rfl,a,b⟩
    simp only [machine,(parse_iff _ _ _).mpr rfl,cert_ok,pair_iff]
    exact ⟨a,b⟩

theorem machine_sound {s p : Stream} (ok : (machine s p).1 = true) : Language s := by
  obtain ⟨k,e,cs,rfl,_,v,r⟩ := (machine_iff _ _).mp ok
  exact ⟨k,e,rfl,v,(satOver_iff_sat v.2.1).mpr (verify_sound r)⟩

theorem unbounded_iff (s : Stream) : Language s ↔ ∃ p, (machine s p).1 = true := by
  constructor
  · rintro ⟨k,e,rfl,valid,sat⟩
    obtain ⟨cs,h⟩ := (sat_iff_verify e).mp ((satOver_iff_sat valid.2.1).mp sat)
    exact ⟨certificate cs,(machine_iff _ _).mpr ⟨k,e,cs,rfl,rfl,valid,h⟩⟩
  · rintro ⟨p,h⟩
    exact machine_sound h

theorem bounded_iff {C d : Nat} (short : CertificateBound C d) (s : Stream) :
    Language s ↔ ∃ p : Stream, p.length ≤ 3*C*s.length^d ∧ (machine s p).1 = true := by
  constructor
  · rintro ⟨k,e,rfl,valid,sat⟩
    obtain ⟨cs,len,ok,_⟩ := (short _ e valid.2.1).mp ⟨valid.2.2,sat⟩
    rw [(checkWithCost_bound _ _).1,check,Bool.and_eq_true] at ok
    have l := (input_bound k e).1
    have size_le : size e ≤ (input k e).length := by omega
    have b := Nat.le_trans len (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left size_le d))
    exact ⟨certificate cs, by rw [cert_length,Nat.mul_assoc]; exact Nat.mul_le_mul_left _ b,
      (machine_iff _ _).mpr ⟨k,e,cs,rfl,rfl,valid,ok.2⟩⟩
  · rintro ⟨p,_,h⟩
    exact machine_sound h

theorem verifier {C : Nat} (short : CertificateBound C 15) :
    (∀ s p, (machine s p).2 ≤ timeLimit s.length p.length) ∧
    (∀ s, Language s ↔ ∃ p : Stream, p.length ≤ 3*C*s.length^15 ∧ (machine s p).1 = true) :=
  ⟨machine_time, bounded_iff short⟩

end Qwe.Bit
