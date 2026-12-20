import Qwe.BitCode

/-! # Reading input and certificates
Bit-list machine. One case dispatch on a fixed number of constructors
including its constant-size output and a call/return frame is one step.
The lengths in the analysis count the initial scan building unary fuel.
Timing functions describe costs, not additional work done by the verifier. -/
namespace Qwe.Bit

def numberTime : Stream → Nat
  | true::xs => 1 + numberTime xs
  | _ => 1

theorem numberTime_le (xs : Stream) : numberTime xs ≤ xs.length + 1 := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons x xs ih => cases x <;> simp only [numberTime,List.length_cons] <;> omega

def wordTime : Nat → Stream → Nat
  | f+1, true::_::xs =>
    1 + numberTime xs + match numeral xs with
      | some (_,ys) => wordTime f ys
      | none => 0
  | _,_ => 1

theorem wordTime_le (f : Nat) (xs : Stream) :
    wordTime f xs ≤ (f+1)*(xs.length+2) := by
  induction f generalizing xs with
  | zero => simp [wordTime]
  | succ f ih =>
    rw [Nat.succ_mul]
    match xs with
    | true::b::xs =>
      have u := numberTime_le xs
      have lt : xs.length ≤ (true::b::xs).length := by simp; omega
      cases e : numeral xs with
      | none => simp only [wordTime,e]; omega
      | some p =>
        obtain ⟨k,ys⟩ := p
        have tail : ys.length ≤ xs.length := by
          rw [(num_iff _ _ _).mp e,List.length_append]
          omega
        have t := Nat.le_trans (ih ys) (Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.le_trans tail lt) 2))
        simp only [wordTime,e]
        omega
    | [] | [true] | false::_ => simp only [wordTime]; omega

def parseTime (xs : Stream) : Nat :=
  let f := xs.length+1
  f + numberTime xs + match numeral xs with
  | none => 1
  | some (_,ys) =>
    1 + wordTime f ys + match readWord f ys with
    | none => 1
    | some (_,zs) => 1 + wordTime f zs + 1

def parseLimit (N : Nat) := (N+1)+(N+1)+2*((N+2)*(N+2))+4

theorem parseTime_le (xs : Stream) : parseTime xs ≤ parseLimit xs.length := by
  have a := numberTime_le xs
  let f := xs.length+1
  have budget : ∀ ys : Stream, ys.length ≤ xs.length →
      wordTime f ys ≤ (xs.length+2)*(xs.length+2) :=
    fun ys h => Nat.le_trans (wordTime_le f ys) (Nat.mul_le_mul_left _ (Nat.add_le_add_right h 2))
  unfold parseTime parseLimit
  dsimp only
  split
  · omega
  next k ys eq =>
    have lt : ys.length ≤ xs.length := by rw [(num_iff _ _ _).mp eq,List.length_append]; omega
    have first := budget ys lt
    split
    · change xs.length+1 + numberTime xs + (1 + wordTime f ys + 1) ≤ _
      omega
    next w zs e =>
      rw [read_sound e,List.length_append] at lt
      have next := budget zs (by omega)
      change xs.length+1 + numberTime xs + (1 + wordTime f ys + (1 + wordTime f zs + 1)) ≤ _
      omega

def triple : Cmd → Stream
  | .eraseL => [false,false,false]
  | .eraseR => [false,false,true]
  | .cancel => [false,true,false]
  | .extendL => [false,true,true]
  | .extendR => [true,false,false]

def certificate (c : List Cmd) : Stream := c.flatMap triple

def readCert : Stream → Option (List Cmd)
  | [] => some []
  | false::false::false::xs => (readCert xs).map (Cmd.eraseL :: ·)
  | false::false::true::xs => (readCert xs).map (Cmd.eraseR :: ·)
  | false::true::false::xs => (readCert xs).map (Cmd.cancel :: ·)
  | false::true::true::xs => (readCert xs).map (Cmd.extendL :: ·)
  | true::false::false::xs => (readCert xs).map (Cmd.extendR :: ·)
  | _ => none

theorem cert_length (c : List Cmd) : (certificate c).length = 3*c.length := by
  induction c with
  | nil => rfl
  | cons a c ih =>
    change (triple a ++ certificate c).length = _
    rw [List.length_append,ih,List.length_cons,Nat.mul_succ]
    cases a <;> simp [triple,Nat.add_comm]

theorem cert_ok (c : List Cmd) : readCert (certificate c) = some c := by
  induction c with
  | nil => rfl
  | cons a c ih =>
    change readCert (triple a ++ certificate c) = _
    cases a <;> simp [triple,readCert,ih]

theorem cert_sound {xs : Stream} {c : List Cmd} (p : readCert xs = some c) :
    xs = certificate c := by
  induction xs using readCert.induct generalizing c <;> simp [readCert] at p
  · rw [p]; rfl
  all_goals
    obtain ⟨u,h,rfl⟩ := p
    rename_i ih
    rw [ih h]
    rfl

/-- A failed final dispatch costs one step as well. -/
def certTime : Stream → Nat
  | _::_::_::xs => certTime xs + 1
  | _ => 1

theorem certTime_le (xs : Stream) : certTime xs ≤ xs.length + 1 := by
  induction xs using certTime.induct <;> simp only [certTime,List.length_cons] <;> omega

end Qwe.Bit
