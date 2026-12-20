import Qwe.CollectSlots

/-! Two eight-step loops on A,Z,B,C,D. The words of the ten
directed gaps are independent, and the same sequence restores
all ten in the second pass. -/
namespace Qwe.Rauzy.Near.Pivot
open Collect

def middle : State :=
  ([up 0 0,up 1 1,up 2 2,up 3 3,up 4 4],
   [up 4 5,up 1 6,up 2 7 true,up 3 8 true,up 0 9])
def right : State :=
  ([up 0 0,up 1 1 false true,up 2 3,up 3 2,up 4 4],
   [up 4 5,up 1 7,up 2 6 true,up 3 8 true true,up 0 9])
def left : State :=
  ([up 0 0,up 1 2,up 2 1,up 3 3 false true,up 4 4],
   [up 4 5,up 1 6 false true,up 2 8 true,up 3 7 true,up 0 9])

def across (a b : Nat) (f : Nat → Bool) (s : State) :=
  rename (switch 1 2) (fun _ => false) (rename (switch a b) f s)

theorem equiv (a b : Nat) (f : Nat → Bool) (s : State) : Equivalent s (across a b f s) :=
  (involutive a b f s).trans (involutive 1 2 _ _)

def R := across 0 3 (fun j => (j == 1) || (j == 2) || (j == 3))
def L := across 3 4 (fun j => j == 4)

private theorem leg {s t : State} {bs : List Bool}
    (ren : Equivalent t s) (p : State) (e : Replay.play p bs = some s) (len : bs.length = 8) :
    Cost 8 p t := by
  obtain ⟨as,go,l⟩ := Replay.path e
  exact ⟨_,_,go,ren.symm,Nat.le_trans (runs_le_length _) (Nat.le_of_eq (l.trans len))⟩

theorem go_right : Cost 8 middle right ∧ Cost 8 right middle := by
  let bs := [false,false,true,false,true,true,false,true]
  have f : Replay.play middle bs = some (R right) := by decide +kernel
  have g : Replay.play right bs = some (R middle) := by decide +kernel
  exact ⟨leg (equiv ..) _ f rfl,leg (equiv ..) _ g rfl⟩

theorem go_left : Cost 8 middle left ∧ Cost 8 left middle := by
  let bs := [true,true,false,true,false,false,true,false]
  have f : Replay.play middle bs = some (L left) := by decide +kernel
  have g : Replay.play left bs = some (L middle) := by decide +kernel
  exact ⟨leg (equiv ..) _ f rfl,leg (equiv ..) _ g rfl⟩

end Qwe.Rauzy.Near.Pivot
