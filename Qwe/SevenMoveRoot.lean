import Qwe.SevenEither
import Qwe.SevenRootRank
import Qwe.SevenFix

/-! §9.3. Keep the two points immediately beyond the first neighbor.
The common root pair is then available in the projection. Lift the
round trip on seven names to the actual labelled input. -/
namespace Qwe.Rauzy.Seven
open Diagram Inversion Marked Promote
variable {F G : Frame} {s t u : State} {m : Place} {D : Expansion}

def ReadyRoot (F : Frame) (s : State) :=
  ∃ G m t, Regular G ∧ Displays F m s ∧ Displays G m t ∧ G.root = F.root ∧
    Proper t ∧ Emb t s id ∧ second F ∈ G.points ∧ B F F.root ∈ G.points ∧
    ∃ i b, Select.Other t i ∧ m i b = T F F.root ∧ m i (!b) = third F ∧
      ∃ u, Projects t u ∧ Proper u ∧
        names u.1 = (names t.1).filter (fun j => j != i) ∧ Clear u ∧ PaperChord.Twisted u

theorem move_root (v : Proper s) (d : Displays F m s) (reg : Regular F)
    (cl : Clear s) (pr : Projects s t) (q : Q t) (long : LongRoot F)
    (rx : Retains s t m (second F)) (ry : Retains s t m (third F)) :
    ∃ w, Proper w ∧ ReadyRoot F w ∧
      LiftBound (SmallSize.bound 7) s w ∧ LiftBound (SmallSize.bound 7) w s := by
  have pr' := pr
  obtain ⟨_,D,_,_,model⟩ := pr'
  obtain ⟨G,rg,e,root,_⟩ := model.display d reg
  obtain ⟨p,c⟩ := EightPairs.enumerate_seven rg e q
  obtain ⟨up,dn⟩ := retained_neighbors v d reg cl pr q.1 e rg root c (by decide)
  have first : p 1 = T F F.root := by rw [←up,←c.root,c.top _ (by decide)]; rfl
  have last : p 13 = B F F.root := by rw [←dn,←c.root,c.bottom _ (by decide)]; rfl
  have mx := rx.mem d e rg q.1 (second_point v d reg long).1 (second_point v d reg long).2.2.1
  have my := ry.mem d e rg q.1 (third_info v d reg long).1 (third_info v d reg long).2
  have mq : B F F.root ∈ G.points := last ▸ c.mem (by decide : 13 < 2*7)
  have ma : T F F.root ∈ G.points := first ▸ c.mem (by decide : 1 < 2*7)
  have step := (model.survive d reg e rg root ma mx).2 rfl
  have next := (model.survive d reg e rg root mx my).1 rfl
  obtain ⟨a,as,bs,out,back,va,⟨n,i,b,da,other,_,x,y,u,pu,vu,ns,_,_,cu,twist⟩,le,le'⟩ :=
    fix_root rg e q
  have expand : Displays F m (expandState D t) := by rw [model.exactRows]; exact d
  obtain ⟨_,go,_,_,_⟩ := model.lift v.1 out
  have valid := go.valid v.1
  obtain ⟨_,ret,_,_,_⟩ := back.lift D valid
  rw [model.exactRows] at ret
  have vw : Proper (expandState D a) := ⟨valid,go.distinct v.2.1,ret.irred valid v.2.2⟩
  obtain ⟨o,big,inside,_⟩ := raise_pair e da expand va.1 valid root.symm
  have small := EightPairs.relocate da va.1 inside
  have one : o i b = T F F.root := by rw [inside i other.1,x,up]
  have three : o i (!b) = third F := by
    rw [inside i other.1,y,up,step]
    exact next
  have start : Valid (expandState D t) := by rw [model.exactRows]; exact v.1
  have l₁ := (LiftBound.short out (Equivalent.refl _) le).expand q.1.1 start valid
  have l₂ := (LiftBound.short back (Equivalent.refl _) le').expand va.1 valid start
  rw [model.exactRows] at l₁ l₂
  exact ⟨_,vw,⟨G,o,a,rg,big,small,root,va,Emb.expand va valid,mx,mq,i,b,other,one,three,
    u,pu,vu,ns,cu,twist⟩,
    l₁,l₂⟩

end Qwe.Rauzy.Seven
