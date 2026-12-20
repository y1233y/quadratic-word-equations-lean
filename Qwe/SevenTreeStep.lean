import Qwe.SevenEither
import Qwe.SevenParallel
import Qwe.SevenNonparallel

/-! In the tree case choose the target on a nonparallel component.
As in §9.4, at a four-point root use the two attempts at the ends of
the top edge. The separate parallel-edge argument below is auxiliary. -/
namespace Qwe.Rauzy.Seven
open Diagram Inversion Marked Promote
variable {F G : Frame} {s t u : State} {m : Place} {k : Nat}
    {y : Point} {p : Nat → Point} {l r : Parity.Tag}

theorem exceptional_parallel (v : Proper s) (d : Displays F m s) (reg : Regular F)
    (cl : Clear s) (pr : Projects s t) (q : Q t) (six : mu s = 6)
    (pu : Projects s u) (vu : Proper u) (sub : names t.1 ⊆ names u.1)
    (e : Displays G m u) (rg : Regular G) (root : G.root = F.root)
    (c : EightPairs.Coordinates G 8 2 p) (diff : ¬ Connected F F.root (p 2)) :
    T F (p 2) = B F (p 2) := by
  obtain ⟨up,dn⟩ := retained_neighbors v d reg cl pu vu e rg root c (by decide)
  have a : T G (p 2) = B F F.root := by
    rw [←dn,←c.root,c.top _ (by decide),c.bottom _ (by decide)]; rfl
  have b : B G (p 2) = T F F.root := by
    rw [←up,←c.root,c.top _ (by decide),c.bottom _ (by decide)]; rfl
  have left : Connected F F.root (B F F.root) :=
    Classical.byContradiction fun h => (away v d reg h).2.2 rfl
  have right : Connected F F.root (T F F.root) :=
    Classical.byContradiction fun h => (away v d reg h).2.1 rfl
  apply parallel_of_tree v d reg pr q six pu vu e rg root sub (c.mem (by decide))
  · rw [a]; exact fun h => diff (left.trans h.symm)
  · rw [a,b]; exact left.symm.trans right

theorem retain_outside (v : Proper s) (d : Displays F m s) (reg : Regular F)
    (cl : Clear s) (pr : Projects s t) (q : Q t) (six : mu s = 6)
    (out : ¬ Connected F F.root y) (np : T F y ≠ B F y) :
    ∃ w o z, Proper w ∧ Displays F o w ∧ Clear w ∧ Projects w z ∧ Q z ∧
      Retains w z o y ∧ LiftBound swapCost s w ∧ LiftBound swapCost w s := by
  by_cases ret : Retains s t m y
  · have zero := (LiftBound.zero (Equivalent.refl s)).mono (Nat.zero_le swapCost)
    exact ⟨s,m,t,v,d,cl,pr,q,ret,zero,zero⟩
  have hit : ∃ i, Hidden s t i ∧ ∃ b, m i b = y := by
    exact Classical.byContradiction fun no => ret (fun i h b e => no ⟨i,h,b,e⟩)
  obtain ⟨i,hid,b,rfl⟩ := hit
  obtain ⟨u,G,k,p,pu,vu,_,ns,rg,e,root,_,lo,hi,c,all⟩ := hid.exchange v cl pr q reg d
  have sub : names t.1 ⊆ names u.1 := fun _ a => ns.mem_iff.mpr (List.mem_cons_of_mem _ a)
  have ok : k = 2 → m i b ≠ p 2 := by
    rintro rfl same
    rw [same] at out np
    exact np (exceptional_parallel v d reg cl pr q six pu vu sub e rg root c out)
  obtain ⟨f,cf,x,y⟩ := c.spare rg lo hi _ ok
  obtain ⟨w,o,z,vw,cw,dw,pw,qw,pairs,go,back⟩ := all f cf
  refine ⟨w,o,z,vw,dw,cw,pw,qw,?_,go,back⟩
  intro j hj a eq
  rcases (pairs (m i b) (o j (!a))).mp ⟨j,a,hj,eq,rfl⟩ with
    (⟨h,_⟩|⟨h,_⟩)|⟨j,g,h,hit,_⟩
  · exact x h.symm
  · exact y h.symm
  · have ij := (hid.pin_inj v pr q.1 d reg h.1 hit.symm).1
    exact h.2 (ij ▸ ns.mem_iff.mpr List.mem_cons_self)

theorem arrange_short (v : Proper s) (d : Displays F m s) (reg : Regular F)
    (b : ClearBase s) (six : mu s = 6) (short : ShortRoot F)
    (hy : y ∈ F.points) (out : ¬ Connected F F.root y) (np : T F y ≠ B F y) :
    Arrange treeCost F (second F) y s := by
  obtain ⟨t,pr,q⟩ := b.base
  obtain ⟨w,o,z,vw,dw,cw,pw,qw,ret,a,a'⟩ := retain_outside v d reg b.clear pr q six out np
  have choice := short_available vw dw reg cw short pw qw out hy ret
  obtain ⟨u,vu,h,h',ready⟩ := choice.arrange vw cw
  have le : swapCost + swapCost ≤ treeCost := Nat.le_add_right ..
  exact ⟨u,vu,(a.trans h).mono le,(h'.trans a').mono le,ready⟩

/-- The same pair can be fixed in both states. Its choice depends
only on the frame. This conclusion does not require equal parities. -/
theorem delete_tree (c : PairOn l r s t) (a : ClearBase s) (b : ClearBase t)
    (six : mu s = 6) (large : 7 < s.1.length) : Smaller treeCost s t := by
  obtain ⟨F,m,n,reg,ds,dt⟩ := c.shared
  have six' := c.mu_eq.symm.trans six
  by_cases h : T F (second F) = B F F.root
  · obtain ⟨y,hy,out,_⟩ := Forest.outside_large c.first ds reg (Nat.le_of_eq six.symm) h
    exact (fix_short c.first ds reg a h hy out).smaller
      (fix_short c.second dt reg b h hy out) c reg
  exact tree_step c reg ds dt a b six six' h large

end Qwe.Rauzy.Seven
