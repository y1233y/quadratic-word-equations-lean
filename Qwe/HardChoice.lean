import Qwe.HardPack

/-! # A consistency test for one triple

The first four zeros in the text have empty intervening words.
The final four zeros have a single 1 between consecutive zeros.
The middle 11 prevents a mixed choice, provided the three exposed
variables are already constrained to [] or [1] by the vertex tests. -/
namespace Qwe.Hard
open Sym

def bit (b : Bool) : Bits := if b then [1] else []

def single (s : Bits) : Prop := ∃ b : Bool, s = bit b

def options : Bits := [0,0,0,0,1,1,0,1,0,1,0,1,0]

def pick (i : Nat) : Test :=
  ⟨[var (5*i+3), con 0, var (5*i), con 0, var (5*i+1), con 0, var (5*i+2), con 0,
    var (5*i+4)], options⟩

def inside (a b c : Bool) := [0] ++ bit a ++ [0] ++ bit b ++ [0] ++ bit c ++ [0]

private theorem options_check : ∀ a b c : Bool, ∀ j : Fin 14,
    (options.drop j.val).take (inside a b c).length = inside a b c → a = b ∧ a = c := by
  decide +kernel

private theorem unique {a b c : Bool} {p q : Bits}
    (e : p ++ inside a b c ++ q = options) : a = b ∧ a = c := by
  have len := congrArg List.length e
  simp only [List.length_append,show options.length = 13 by decide] at len
  apply options_check _ _ _ ⟨p.length,by omega⟩
  rw [←e,List.append_assoc,List.drop_left,List.take_left]

theorem pick_sound {h : Val} {i : Nat} (good : Meets h (pick i))
    (x : single (h (5*i))) (y : single (h (5*i+1))) (z : single (h (5*i+2))) :
    ∃ b, h (5*i) = bit b ∧ h (5*i+1) = bit b ∧ h (5*i+2) = bit b := by
  obtain ⟨a,u⟩ := x
  obtain ⟨b,v⟩ := y
  obtain ⟨c,w⟩ := z
  have e : h (5*i+3) ++ inside a b c ++ h (5*i+4) = options := by
    simpa [Meets,eval,pick,image,u,v,w,inside,List.append_assoc] using good
  obtain ⟨rfl,rfl⟩ := unique e
  exact ⟨_,u,v,w⟩

/-- Slots 0,1,2 give the same bit. Slots 3 and 4 consume the unused part. -/
def encode (chosen : Nat → Bool) : Val := fun j =>
  let b := chosen (j/5)
  if j%5 = 3 then (if b then [0,0,0,0,1,1] else [])
  else if j%5 = 4 then (if b then [] else [1,1,0,1,0,1,0,1,0])
  else bit b

theorem encode_slot (g : Nat → Bool) (i k : Nat) (small : k < 3) :
    encode g (5*i+k) = bit (g i) := by
  simp only [encode,show (5*i+k)/5 = i by omega,show (5*i+k)%5 ≠ 3 by omega,
    show (5*i+k)%5 ≠ 4 by omega, ↓reduceIte]

theorem pick_complete (g : Nat → Bool) (i : Nat) : Meets (encode g) (pick i) := by
  have l : encode g (5*i+3) = if g i then [0,0,0,0,1,1] else [] := by
    simp [encode,show (5*i+3)/5 = i by omega,show (5*i+3)%5 = 3 by omega]
  have r : encode g (5*i+4) = if g i then [] else [1,1,0,1,0,1,0,1,0] := by
    simp [encode,show (5*i+4)/5 = i by omega,show (5*i+4)%5 = 4 by omega]
  have u : encode g (5*i) = bit (g i) := encode_slot g i 0 (by decide)
  have v := encode_slot g i 1 (by decide)
  have w := encode_slot g i 2 (by decide)
  cases e : g i <;> simp [Meets,eval,image,pick,u,v,w,l,r,e,bit,options]

theorem pick_binary (i : Nat) : Binary (pick i) := by simp [Binary,pick,options]
theorem pick_clean (i : Nat) : score (pick i).text = 0 := by rfl

theorem pick_occ (x i : Nat) :
    occ x (pick i).pat ≤ 1 ∧ (0 < occ x (pick i).pat → 5*i ≤ x ∧ x < 5*i+5) := by
  simp only [pick,occ,Sym.var.injEq,reduceCtorEq, ↓reduceIte]
  repeat' first | omega | split

end Qwe.Hard
