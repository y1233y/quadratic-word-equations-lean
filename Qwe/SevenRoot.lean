import Qwe.PaperLiteral
import Qwe.PaperSevenParity
import Qwe.PaperExchangeResults
import Qwe.SevenTargetDefs
import Qwe.SevenJoin

/-! The same eight winning rows work in either class. Deleting the
last upper name then gives the corresponding six-name row. -/
namespace Qwe.Rauzy.Seven
open Finite Diagram
variable {s : State}

section
open Qwe.PaperExchange Qwe.PaperExchange.SevenParity
def atRoot (i : Bool) := if i then anchor1 else anchor0
def outward := [true,true,true,true,true,false,true,false]
def inward := [true,true,true,true,false,true,false,false,false,false]

/-- The very same two words on the fourteen numbered points and
the corresponding normalized signed rows of Appendix A.2. -/
theorem point_trips (i : Bool) :
    row (representative i) = rep i ∧ row (atRoot i) = rootRow i ∧
    target cycle (atRoot i) = true ∧
    Qwe.PaperExchange.replay cycle (extension cycle (representative i)) outward =
      extension cycle (atRoot i) ∧
    Qwe.PaperExchange.replay cycle (extension cycle (atRoot i)) inward =
      extension cycle (representative i) ∧
    Local.replay (row (representative i)) outward = some (row (atRoot i)) ∧
    Local.replay (row (atRoot i)) inward = some (row (representative i)) := by
  cases i <;> decide +kernel

theorem prescribed (i : Bool) :
    Local.Path (rep i) 8 (rootRow i) ∧ Local.Path (rootRow i) 10 (rep i) := by
  obtain ⟨a,b,_,_,_,go,back⟩ := point_trips i
  rw [a,b] at go back
  exact ⟨Local.replay_path go,Local.replay_path back⟩
end

theorem to_root (q : Marked.Q s) :
    ∃ i t as bs, Path s as t ∧ Path t bs s ∧ Proper t ∧ Bare (state (rootRow i)) t ∧
      as.length ≤ SmallSize.bound 7 ∧ bs.length ≤ SmallSize.bound 7 := by
  obtain ⟨i,u,_,_,p,r,vu,h⟩ := paper_reduce q
  have undo : Bare u (state (rep i)) := Equivalent.symm h
  obtain ⟨_,t,path,_,same⟩ := realize (prescribed i).1 (undo.valid vu.1) h
  have vt := path.valid vu.1
  obtain ⟨_,w,back,_,eq⟩ := realize (prescribed i).2
    (Bare.valid (s := t) (t := state (rootRow i)) (Equivalent.symm same) vt) same
  have ret : Bare u w := Equivalent.trans undo eq
  obtain ⟨_,close⟩ := Paper.literal_return (path.append back) vu.1 vu.2.1 ret
  have returnPath := back.append close
  have ok : Proper t := ⟨vt,path.distinct vu.2.1,returnPath.irred vt vu.2.2⟩
  obtain ⟨_,toT,le⟩ := SmallSize.shorten q.1.1 (p.append path)
  obtain ⟨_,toS,le'⟩ := SmallSize.shorten vt (returnPath.append r)
  rw [q.2.1] at le
  rw [toS.length,q.2.1] at le'
  exact ⟨i,t,_,_,toT,toS,ok,same,le,le'⟩

end Qwe.Rauzy.Seven
