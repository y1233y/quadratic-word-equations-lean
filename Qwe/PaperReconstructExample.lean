import Qwe.PaperReconstruct

/-! §6.1. Label the three upper and three lower gaps by different
letters. Number x,y,z by 0,1,2. The common start changes only at y. -/
namespace Qwe.Rauzy.Diagram.Reconstruct.Example

def h : Point := some (0,false)
def a : Point := some (0,true)
def b : Point := some (1,true)
def u : Point := some (2,false)
def v : Point := some (2,true)

def tag (i : Nat) : Signed.Row := [(.con i,false)]

def pos (i g : Nat) : Cell := ⟨i,false,tag g⟩
def neg (i g : Nat) : Cell := ⟨i,true,tag g⟩

def lower : Row := [pos 1 4,neg 2 5,pos 0 6]
def before : State := ([pos 0 1,pos 2 2,pos 1 3],lower)
def after : State := ([pos 2 2,pos 0 1,pos 1 3],lower)

def frame : Frame :=
  ⟨none, both a u (tag 1) ++ both v h (tag 2) ++ both b none (tag 3),
    both b v (tag 4) ++ both u h (tag 5) ++ both a none (tag 6)⟩

def loc (start : Point) : Place
  | 0,d => if d then a else h
  | 1,d => if d then b else start
  | _,d => if d then v else u

theorem three :
    Regular frame ∧ Valid before ∧ Valid after ∧ Distinct before ∧ Distinct after ∧
    Displays frame (loc h) before ∧ Displays frame (loc u) after ∧
    Turn before true after ∧
    initial (loc h) frame.root before.1 = h ∧ initial (loc u) frame.root after.1 = u ∧
    T frame a = u ∧ L frame (loc h) before u = v ∧
    front (loc u) frame.root after.1 = v ∧
    (a,u,tag 1) ∈ gaps (loc u) none after.1 ∧ (v,h,tag 2) ∈ gaps (loc u) none after.1 ∧
    gaps (loc h) none before.2 = gaps (loc u) none after.2 := by
  have step : Win lower before.1 after.1 :=
    .pos (x := pos 1 4) (y := pos 0 1) (g := tag 3)
      (w := [neg 2 5,pos 0 6]) (u := [pos 2 2]) (v := []) (by decide)
  have first : Distinct before :=
    ⟨0,1,[2,1],[2,0],rfl,rfl,by decide⟩
  have second : Distinct after :=
    ⟨2,1,[0,1],[2,0],rfl,rfl,by decide⟩
  refine ⟨⟨?_,?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩,first,second,⟨rfl,.rfl,.rfl⟩,⟨rfl,?_,.rfl⟩,
    .bottom step second,rfl,rfl,rfl,rfl,rfl,?_,?_,rfl⟩ <;> decide +kernel

end Qwe.Rauzy.Diagram.Reconstruct.Example
