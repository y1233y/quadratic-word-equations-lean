import Qwe.SevenRoot
import Qwe.SevenRootPair
import Qwe.SevenTargetCut

/-! A prescribed deletion on fourteen points. The pair is defined
by the two matchings alone, independent of the parity class. -/
namespace Qwe.Rauzy.Seven
open Diagram Select Promote
variable {s : State} {F : Frame} {m : Place}

def RootChoice (F : Frame) (t : State) :=
  ∃ n e b, Displays F n t ∧ Other t e ∧ (names t.1).getLast? = some e ∧
    n e b = T F F.root ∧ n e (!b) = T F (B F (T F F.root)) ∧
    ∃ u, Marked.Projects t u ∧ Proper u ∧
      names u.1 = (names t.1).filter (fun x => x != e) ∧ u.1.length = 6 ∧
      Marked.cycles u = 1 ∧ Clear u ∧ PaperChord.Twisted u

theorem fix_root (reg : Regular F) (disp : Displays F m s) (q : Marked.Q s) :
    ∃ t as bs, Path s as t ∧ Path t bs s ∧ Proper t ∧ RootChoice F t ∧
      as.length ≤ SmallSize.bound 7 ∧ bs.length ≤ SmallSize.bound 7 := by
  obtain ⟨i,t,as,bs,out,back,v,h,lo,hi⟩ := to_root q
  obtain ⟨n,d⟩ := (Cost.of_path out).displays q.1.1 |>.mp ⟨m,disp⟩
  obtain ⟨e,o,le,b,x,y⟩ := root_pair reg v d i h
  exact ⟨t,as,bs,out,back,v,⟨n,e,b,d,o,le,x,y,root_cut v i h e le⟩,lo,hi⟩

end Qwe.Rauzy.Seven
