import Qwe.EightLift
import Qwe.SevenProjectFrame

/-! §9.2. Open an arbitrary member of J and perform an exchange in
the actual coordinates of the original displayed state. -/
namespace Qwe.Rauzy.Seven
open Diagram Parity Promote EightPairs

variable {s t u : State} {F G : Frame} {m : Place} {i K : Nat}
  {l r : Tag} {x y : Point}

theorem Hidden.open_pair (h : Hidden s t i) (v : Proper s) (cl : Clear s)
    (pr : Marked.Projects s t) (q : Marked.Q t) (reg : Regular F) (d : Displays F m s) :
    ∃ u G k p, Marked.Projects s u ∧ Proper u ∧ ClearBase u ∧
      (names u.1).Perm (i :: names t.1) ∧ Regular G ∧ Displays G m u ∧
      G.root = F.root ∧ G.points ⊆ F.points ∧ 2 ≤ k ∧ k ≤ 8 ∧ Coordinates G 8 k p ∧
      (∀ a b, a ∈ G.points → b ∈ G.points →
        (Diagram.T F a = b → Diagram.T G a = b) ∧ (Diagram.B F a = b → Diagram.B G a = b)) ∧
      (∀ f, Candidate k f → Exposed F (p f.1) (p f.2) s) := by
  obtain ⟨u,pu,vu,bu,ns,size,_⟩ := open_hidden v cl pr q h.1 h.2
  obtain ⟨keep,D,a,b,model⟩ := pu
  obtain ⟨G,rg,du,root,sub⟩ := model.display d reg
  obtain ⟨k,p,lo,hi,c⟩ := enumerate_eight rg du vu model.unique_slots bu size
  exact ⟨u,G,k,p,⟨keep,D,a,b,model⟩,vu,bu,ns,rg,du,root,sub,lo,hi,c,
    fun _ _ => model.survive d reg du rg root,
    fun f hf => ⟨m,u,G,k,p,f,d,⟨keep,D,a,b,model⟩,vu,bu,rg,du,root.symm,lo,hi,c,hf,rfl,rfl⟩⟩

/-- Opening a particular hidden variable is a bounded operation with
a prescribed effect on *all* hidden pairs. -/
theorem Hidden.exchange (h : Hidden s t i) (v : Proper s) (cl : Clear s)
    (pr : Marked.Projects s t) (q : Marked.Q t) (reg : Regular F) (d : Displays F m s) :
    ∃ u G k p, Marked.Projects s u ∧ Proper u ∧ ClearBase u ∧
      (names u.1).Perm (i :: names t.1) ∧ Regular G ∧ Displays G m u ∧
      G.root = F.root ∧ G.points ⊆ F.points ∧ 2 ≤ k ∧ k ≤ 8 ∧ Coordinates G 8 k p ∧
      ∀ f, Candidate k f → ∃ w o z, Proper w ∧ Clear w ∧ Displays F o w ∧
        Marked.Projects w z ∧ Marked.Q z ∧
        (∀ x y, Hides w z o x y ↔ EitherOrder x y (p f.1) (p f.2) ∨ Hides s u m x y) ∧
        LiftBound swapCost s w ∧ LiftBound swapCost w s := by
  obtain ⟨u,G,k,p,pu,vu,bu,ns,rg,du,root,sub,lo,hi,c,_⟩ := h.open_pair v cl pr q reg d
  exact ⟨u,G,k,p,pu,vu,bu,ns,rg,du,root,sub,lo,hi,c,fun _ af =>
    swap_projected v cl d pu vu bu rg du root.symm lo hi c af⟩

def Available (F : Frame) (x y : Point) (s : State) : Prop :=
  AtPair F x y s ∨ Exposed F x y s ∨ Exposed F y x s

theorem Available.arrange (a : Available F x y s) (v : Proper s) (cl : Clear s) :
    Arrange swapCost F x y s := by
  rcases a with h|h|h
  · exact h.arrange v
  · exact h.arrange v cl
  obtain ⟨w,vw,p,q,b⟩ := h.arrange v cl
  exact ⟨w,vw,p,q,b.flip⟩

theorem Available.smaller (a : Available F x y s) (b : Available F x y t)
    (c : PairOn l r s t) (reg : Regular F) (cs : Clear s) (ct : Clear t) :
    Smaller swapCost s t :=
  (a.arrange c.first cs).smaller (b.arrange c.second ct) c reg

end Qwe.Rauzy.Seven
