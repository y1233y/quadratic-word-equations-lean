import Qwe.InvColorParity

/-! §10.3. Prescribe a jump bit at each variable. The color before its
occurrence is the initial color plus all earlier jumps. A pin in the
opposite orientation receives the color after this jump. -/
namespace Qwe.Rauzy.Inversion
open Qwe.Chords Select Diagram

def prior (l : List Nat) (i j : Nat) : Bool := decide (l.idxOf j < l.idxOf i)

def tone (u : Row) (x : Bits) (a : Bool) (i : Nat) (b : Bool) : Bool :=
  (a ^^ Chords.parity (names u) (fun j => prior (names u) i j && x j)) ^^
    ((signAt u i != b) && x i)

variable {s : State} {u : Row} {i : Nat} {x : Bits} {a b : Bool}

private theorem diagonal (v : Valid s) (hi : i ∈ names s.1) (x : Bits) :
    dot (mat s) (names s.1) x i =
      (((signAt s.1 i != signAt s.2 i) && x i) ^^
      (Chords.parity (names s.1) (fun j => prior (names s.1) i j && x j) ^^
       Chords.parity (names s.2) (fun j => prior (names s.2) i j && x j))) := by
  let diag (j : Nat) := if i = j then ((signAt s.1 i != signAt s.2 i) && x i) else false
  have d : Chords.parity (names s.1) diag = ((signAt s.1 i != signAt s.2 i) && x i) := by
    rw [parity_single v.1 hi (fun j _ ne => by simp [diag,Ne.symm ne])]
    simp [diag]
  rw [←d,← parity_perm v.2 (fun j => prior (names s.2) i j && x j),
    ← parity_xor,← parity_xor]
  apply parity_congr
  intro j _
  by_cases eq : i = j
  · subst j
    simp [mat,Negative.negative,forget,strip,diag,prior]
  · simp [diag,eq,mat,U,V,prior,xor_and]
    rfl

private theorem scalar : ∀ a x y z p q r : Bool,
    ((((p != q) && z) ^^ (x ^^ y)) = false) ↔
    (((a ^^ x) ^^ ((p != r) && z)) = ((a ^^ y) ^^ ((q != r) && z))) := by
  decide

theorem tone_iff (v : Valid s) (hi : i ∈ names s.1) (a b : Bool) (x : Bits) :
    dot (mat s) (names s.1) x i = false ↔ tone s.1 x a i b = tone s.2 x a i b := by
  rw [diagonal v hi]
  exact scalar ..

theorem tone_head (c : Cell) (u : Row) (x : Bits) (a : Bool) :
    tone (c::u) x a c.name c.sign = a := by
  have zero : Chords.parity (names (c::u)) (fun j => prior (names (c::u)) c.name j && x j) = false :=
    parity_zero (fun j _ => by simp [prior,names])
  rw [tone,zero]
  simp [signAt_cons]

theorem tone_exit (c : Cell) (u : Row) (x : Bits) (a : Bool) :
    tone (c::u) x a c.name (!c.sign) = (a ^^ x c.name) := by
  have zero : Chords.parity (names (c::u)) (fun j => prior (names (c::u)) c.name j && x j) = false :=
    parity_zero (fun j _ => by simp [prior,names])
  rw [tone,zero]
  simp [signAt_cons]

theorem tone_tail {c : Cell} (nd : (names (c::u)).Nodup) (hi : i ∈ names u)
    (x : Bits) (a b : Bool) :
    tone (c::u) x a i b = tone u x (a ^^ x c.name) i b := by
  have fresh := (List.nodup_cons.mp nd).1
  have different (j : Nat) (hj : j ∈ names u) : c.name ≠ j := fun e => fresh (e.symm ▸ hj)
  have ne := different i hi
  have rest : Chords.parity (names u) (fun j => prior (names (c::u)) i j && x j) =
      Chords.parity (names u) (fun j => prior (names u) i j && x j) := by
    apply parity_congr
    intro j hj
    have ne' := different j hj
    simp [prior,names,List.idxOf_cons,ne,ne']
    rfl
  have lt : prior (names (c::u)) i c.name = true := by
    simp [prior,names,List.idxOf_cons,ne]
  rw [tone,tone,signAt_cons,ite_eq_right ne.symm]
  change ((a ^^ Chords.parity (c.name :: names u) _) ^^ _) = _
  rw [Chords.parity,rest,lt,Bool.true_and,←Bool.xor_assoc a (x c.name)]

end Qwe.Rauzy.Inversion
