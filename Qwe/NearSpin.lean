import Qwe.Cleared
import Qwe.NearBasis
import Qwe.InducedRun
import Qwe.ChainsCanonical

/-! All rotations that move a common final chain to the upper
head have the same winning side. Their product is a single rotation
of the prefix preceding the last letter. -/
namespace Qwe.Rauzy.Near
open Select Promote Chains

def Rotate (s t : State) :=
  s.2 = t.2 ∧ ∃ u v : Row, ∃ z : Cell,
    s.1 = (u ++ v) ++ [z] ∧ t.1 = (v ++ u) ++ [z]

variable {s t w : State} {i j : Nat} {u v : Row} {x y : Cell}

theorem Rotate.refl (p : Proper s) : Rotate s s := by
  have h : s.1 ≠ [] := by
    have m := x_mem p
    simp only [Mem,names] at m
    rintro e; simp [e] at m
  have eq := List.dropLast_concat_getLast h
  exact ⟨rfl,[],_,_,eq.symm,by simpa using eq.symm⟩

theorem Rotate.symm (r : Rotate s t) : Rotate t s := by
  obtain ⟨a,u,v,z,h,k⟩ := r
  exact ⟨a.symm,v,u,z,k,h⟩

theorem Rotate.trans (r : Rotate s t) (q : Rotate t w) : Rotate s w := by
  obtain ⟨a,u,v,z,h,k⟩ := r
  obtain ⟨b,p,l,c,e,f⟩ := q
  obtain ⟨j,rfl⟩ := List.append_singleton_inj.mp (k.symm.trans e)
  refine ⟨a.trans b,?_⟩
  rcases List.append_eq_append_iff.mp j with ⟨r,rfl,rfl⟩|⟨r,rfl,rfl⟩
  · exact ⟨r,l++v,z,by simpa using h,by simpa using f⟩
  · exact ⟨u++p,r,z,by simpa using h,by simpa using f⟩

theorem Rotate.valid (r : Rotate s t) (a : Valid s) : Valid t := by
  obtain ⟨b,u,v,z,h,k⟩ := r
  have q : (names s.1).Perm (names t.1) := by
    rw [h,k]
    exact ((List.perm_append_comm.append_right _).map Cell.name)
  exact ⟨q.nodup a.1,by rw [←b]; exact q.symm.trans a.2⟩

theorem Rotate.both (r : Rotate s t) (c : Cleared s) :
    Cost 1 s t ∧ Cost 1 t s ∧ Proper t := by
  have vt := r.valid c.ok.1
  obtain ⟨b,u,v,z,h,k⟩ := r
  have l := c.last h
  obtain ⟨_,_,_,hb,_⟩ := heads c.ok
  obtain ⟨y,w,e,n,_⟩ := List.map_eq_cons_iff.mp hb
  have yname := n.trans l
  have zsign := c.sign (x := z) (y := y) (by simp [h]) (by simp [e]) yname.symm
    (by obtain ⟨_,_,p⟩ := c.base; rw [←l]; exact p.second)
  have rwz : (⟨y.name,y.sign,z.gap⟩ : Cell) = z := by rw [yname,←zsign]
  have f : Return.Induced.Run 1 s t := by
    have a := (Return.Induced.spin y w u v [] z.gap).bottom
    rw [rwz] at a
    rw [←(Prod.eta s),←(Prod.eta t),h,k,←b,e]
    exact a
  have g : Return.Induced.Run 1 t s := by
    have a := (Return.Induced.spin y w v u [] z.gap).bottom
    rw [rwz] at a
    rw [←(Prod.eta s),←(Prod.eta t),h,k,←b,e]
    exact a
  obtain ⟨diff,_,back,_⟩ := (g vt).2 c.ok.2.1
  exact ⟨f.cost c.ok.1 diff,g.cost vt c.ok.2.1,vt,diff,back.irred vt c.ok.2.2⟩

theorem Rotate.unfolded (r : Rotate s t) (d : Deck)
    (single : ∀ z l, s.1 = l ++ [z] → ∃ w : Cell, d.read false z = [w]) :
    Rotate (d.expand s) (d.expand t) := by
  obtain ⟨b,u,v,z,h,k⟩ := r
  obtain ⟨w,e⟩ := single _ _ h
  exact ⟨by simp [Deck.expand,expand,b],u.flatMap (d.read false),v.flatMap (d.read false),w,
    by simp [Deck.expand,expand,h,e],by simp [Deck.expand,expand,k,e]⟩

theorem Rotate.merged (r : Rotate s t) (x y : Cell) (g : Signed.Row)
    (c : Cleared s) (ne : y.name ≠ Y s) :
    Rotate ((Merge.merged x y g).expand s) ((Merge.merged x y g).expand t) := by
  apply r.unfolded
  intro z l h
  have diff : z.name ≠ y.name := by rwa [←c.last h,ne_comm]
  cases z with
  | mk i b j =>
    change i ≠ y.name at diff
    cases b <;> simp [Deck.read,Merge.merged,Shuffle.chain,Shuffle.atoms,diff]

end Qwe.Rauzy.Near
