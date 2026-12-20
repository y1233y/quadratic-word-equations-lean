import Qwe.NearGroups
import Qwe.NearReplay
import Qwe.EquivalentExpand
import Qwe.OrderedLift
import Qwe.RootEquiv

/-! The directed five-name cycle of §14.3, with a distinct oriented
label in each gap. At either endpoint use the same indices for A,B,C,D
and i for the fifth name, changing references as needed. -/
namespace Qwe.Rauzy.Near.Collect
open Diagram

def up (x k : Nat) (b := false) (r := false) : Cell := ⟨x,b,[(.con k,r)]⟩

def outer (i : Nat) : State :=
  ([up 0 0, up i 1, up 2 2, up 3 3, up 4 4],
   [up 4 5, up 2 6 true, up 3 7 true, up i 8, up 0 9])

def center (i : Nat) : State :=
  ([up 0 0, up 2 2, up i 1 false true, up 3 3, up 4 4],
   [up 4 5, up 2 7 true true, up i 6, up 3 8 true, up 0 9])

def free (i : Nat) := i ≠ 0 ∧ i ≠ 2 ∧ i ≠ 3 ∧ i ≠ 4

def switch (a b i : Nat) : Nat := if i = a then b else if i = b then a else i

theorem involutive (a b : Nat) (d : Nat → Bool) (s : State) :
    Equivalent s (rename (switch a b) d s) := by
  have id (i) : switch a b (switch a b i) = i := by unfold switch; grind
  exact ⟨_,_,fun x y h => (id x).symm.trans ((congrArg (switch a b) h).trans (id y)),
    fun y => ⟨_,id y⟩,rfl⟩

private theorem forward : Cost 8 (outer 1) (center 1) := by
  let mid := rename (switch 1 3) (fun j => j == 3) (center 1)
  have h : Replay.play (outer 1) [true,false,false,true,false,true,true,true] = some mid := by
    decide +kernel
  obtain ⟨as,p,len⟩ := Replay.path h
  exact ⟨_,_,p,(involutive _ _ _ _).symm, Nat.le_trans (runs_le_length as) (Nat.le_of_eq len)⟩

private theorem backward : Cost 6 (center 1) (outer 1) := by
  let last := rename (switch 1 2) (fun j => j == 2) (outer 1)
  have h : Replay.play (center 1) [true,true,false,true,false,true] = some last := by
    decide +kernel
  obtain ⟨as,p,len⟩ := Replay.path h
  exact ⟨_,_,p,(involutive _ _ _ _).symm, Nat.le_trans (runs_le_length as) (Nat.le_of_eq len)⟩

theorem costs {i : Nat} (h : free i) :
    Cost 8 (outer i) (center i) ∧ Cost 6 (center i) (outer i) ∧
    Valid (outer i) ∧ Valid (center i) := by
  obtain ⟨h0,h2,h3,h4⟩ := h
  have o : Equivalent (outer 1) (outer i) := by
    refine (involutive 1 i (fun _ => false) _).trans ?_
    have eq : rename (switch 1 i) (fun _ => false) (outer 1) = outer i := by
      simp [rename,paint,up,outer,switch,Ne.symm h0,Ne.symm h2,Ne.symm h3,Ne.symm h4]
    rw [eq]; exact .refl _
  have c : Equivalent (center 1) (center i) := by
    refine (involutive 1 i (fun _ => false) _).trans ?_
    have eq : rename (switch 1 i) (fun _ => false) (center 1) = center i := by
      simp [rename,paint,up,center,switch,Ne.symm h0,Ne.symm h2,Ne.symm h3,Ne.symm h4]
    rw [eq]; exact .refl _
  exact ⟨forward.equiv o c,backward.equiv c o,o.valid (by unfold Valid; decide),
    c.valid (by unfold Valid; decide)⟩

theorem proper {s t : State} {j k : Nat} (p : Proper s) (go : Cost j s t) (back : Cost k t s) :
    Proper t := by
  obtain ⟨_,_,f,e,_⟩ := go
  have vt := e.valid (f.valid p.1)
  obtain ⟨_,_,b,r,_⟩ := back
  exact ⟨vt,e.distinct (f.distinct p.2.1),b.irred vt (r.symm.irred p.2.2)⟩

end Qwe.Rauzy.Near.Collect
