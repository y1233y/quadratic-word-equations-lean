import Qwe.SevenRemaining
import Qwe.EightApart
import Qwe.SevenSeparate

/-! §9.5. Retaining the two points on different original cycles
suffices. Select a separating tree edge, open it, and exchange it
for their pair on the resulting sixteen-point diagram. -/
namespace Qwe.Rauzy.Seven
open Diagram Inversion Marked Promote
variable {F G : Frame} {s t u : State} {m : Place} {a x y : Point}
    {k : Nat} {p : Nat → Point}

def Retains (s t : State) (m : Place) (x : Point) :=
  ∀ i, Hidden s t i → ∀ b, m i b ≠ x

def Interior (F : Frame) (x : Point) :=
  x ≠ F.root ∧ x ≠ T F F.root ∧ x ≠ B F F.root

theorem Retains.mem (h : Retains s t m x) (d : Displays F m s) (e : Displays G m t)
    (reg : Regular G) (v : Proper t) (hx : x ∈ F.points) (ne : x ≠ F.root) : x ∈ G.points := by
  obtain ⟨i,hi,b,rfl⟩ := retained_pin d hx ne h
  exact pin_points e reg v i hi b

theorem Retains.mono (h : Retains s t m x) (sub : names t.1 ⊆ names u.1) :
    Retains s u m x :=
  fun _ hid => h _ ⟨hid.1,fun m => hid.2 (sub m)⟩

theorem retained_neighbors (v : Proper s) (d : Displays F m s) (reg : Regular F)
    (c : Clear s) (pr : Projects s u) (w : Proper u) (du : Displays G m u)
    (rg : Regular G) (root : G.root = F.root) {j : Nat} (coord : EightPairs.Coordinates G j k p) (pos : 0 < 2*j) :
    T G G.root = T F F.root ∧ B G G.root = B F F.root := by
  have here : G.root ∈ G.points := coord.root ▸ coord.mem pos
  have orig : F.root ∈ F.points := by
    have ne : s.1 ≠ [] := by
      obtain ⟨_,_,a,_,_⟩ := Select.heads v
      intro h
      simp [h,names] at a
    exact ((auxiliary_support m F.root ne).trans (d.top.map Prod.fst)).mem_iff.mp
      List.mem_cons_self
  have ht : Retains s u m (T F F.root) :=
    fun _ h b => (h.avoid v pr w d reg c b).2.1
  have hb : Retains s u m (B F F.root) :=
    fun _ h b => (h.avoid v pr w d reg c b).2.2
  have top := (d.gap_perfect reg false).closed orig
  have bot := (d.gap_perfect reg true).closed orig
  have mx := ht.mem d du rg w top.1 top.2.1
  have my := hb.mem d du rg w bot.1 bot.2.1
  obtain ⟨_,_,_,_,model⟩ := pr
  rw [root] at here ⊢
  exact ⟨(model.survive d reg du rg root here mx).1 rfl,
    (model.survive d reg du rg root here my).2 rfl⟩

theorem across_tree (v : Proper s) (d : Displays F m s) (reg : Regular F)
    (c : Clear s) (pr : Projects s t) (q : Q t) (six : mu s = 6)
    (hx : x ∈ F.points) (hy : y ∈ F.points) (ax : Interior F x) (ay : Interior F y)
    (apart : ¬ Connected F x y) (rx : Retains s t m x) (ry : Retains s t m y) :
    Available F x y s := by
  obtain ⟨i,hi,b,rfl⟩ := retained_pin d hx ax.1 rx
  obtain ⟨j,hj,a,rfl⟩ := retained_pin d hy ay.1 ry
  obtain ⟨_,u,_,pu,vu,bu,ns,len,_,sep⟩ := choose_opening v d reg c pr q six hi hj apart
  have mu' := pu
  obtain ⟨_,_,_,_,model⟩ := mu'
  obtain ⟨G,rg,e,root,_⟩ := model.display d reg
  obtain ⟨k,p,lo,hi',coord⟩ := EightPairs.enumerate_eight rg e vu model.unique_slots bu len
  obtain ⟨up,dn⟩ := retained_neighbors v d reg c pu vu e rg root coord (by decide)
  have sub : names t.1 ⊆ names u.1 := fun _ h => ns.mem_iff.mpr (List.mem_cons_of_mem _ h)
  have mx := (rx.mono sub).mem d e rg vu hx ax.1
  have my := (ry.mono sub).mem d e rg vu hy ay.1
  have same {z} (h : Interior F z) : z ≠ G.root ∧ z ≠ T G G.root ∧ z ≠ B G G.root := by
    rw [up,dn,root]; exact h
  obtain ⟨f,cf,h⟩ := coord.apart rg lo hi' mx my (same ax) (same ay) (sep e rg)
  rcases h with ⟨x,y⟩|⟨x,y⟩
  · exact .inr (.inl ⟨m,u,G,k,p,f,d,pu,vu,bu,rg,e,root.symm,lo,hi',coord,cf,x.symm,y.symm⟩)
  · exact .inr (.inr ⟨m,u,G,k,p,f,d,pu,vu,bu,rg,e,root.symm,lo,hi',coord,cf,y.symm,x.symm⟩)

end Qwe.Rauzy.Seven
