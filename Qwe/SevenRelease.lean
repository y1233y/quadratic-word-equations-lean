import Qwe.SevenShort

/-! Opening an endpoint. An attempted exchange can fail to retain
the chosen point only when that point is number 2 in a four-point
root cycle, so its new top neighbor is the old bottom root neighbor. -/
namespace Qwe.Rauzy.Seven
open Diagram Inversion Marked Promote
variable {F G : Frame} {s t u : State} {m : Place} {k i : Nat}
  {x y : Point} {p : Nat → Point} {b : Bool}

structure Opening (F : Frame) (s t : State) (m : Place) (i : Nat)
    (u : State) (G : Frame) (k : Nat) (p : Nat → Point) : Prop where
  pr : Projects s u
  ok : Proper u
  base : ClearBase u
  perm : (names u.1).Perm (i :: names t.1)
  reg : Regular G
  display : Displays G m u
  root : G.root = F.root
  lo : 2 ≤ k
  hi : k ≤ 8
  coord : EightPairs.Coordinates G 8 k p

theorem opening (h : Hidden s t i) (v : Proper s) (d : Displays F m s) (reg : Regular F)
    (cl : Clear s) (pr : Projects s t) (q : Q t) :
    ∃ u G k p, Opening F s t m i u G k p := by
  obtain ⟨u,G,k,p,a,b,c,ns,r,e,root,_,lo,hi,coord,_⟩ := h.open_pair v cl pr q reg d
  exact ⟨u,G,k,p,a,b,c,ns,r,e,root,lo,hi,coord⟩

theorem Opening.sub (a : Opening F s t m i u G k p) : names t.1 ⊆ names u.1 :=
  fun _ h => a.perm.mem_iff.mpr (List.mem_cons_of_mem _ h)

theorem Opening.keeps (a : Opening F s t m i u G k p) (v : Proper s) (d : Displays F m s)
    (reg : Regular F) (pr : Projects s t) (q : Q t) (h : Hidden s t i) (b : Bool) :
    Retains s u m (m i b) := by
  intro j hj z eq
  have same := (h.pin_inj v pr q.1 d reg hj.1 eq.symm).1
  exact hj.2 (same ▸ a.perm.mem_iff.mpr List.mem_cons_self)

theorem Opening.next (a : Opening F s t m i u G k p) (v : Proper s) (d : Displays F m s)
    (reg : Regular F) (cl : Clear s) (small : k = 2) :
    T G (p 2) = B F F.root := by
  subst k
  have e := (retained_neighbors v d reg cl a.pr a.ok a.display a.reg a.root a.coord (by decide)).2
  rw [←e,←a.coord.root,a.coord.top _ (by decide),a.coord.bottom _ (by decide)]
  rfl

theorem Opening.survive (a : Opening F s t m i u G k p) (d : Displays F m s)
    (reg : Regular F) (hx : x ∈ G.points) (hy : y ∈ G.points) :
    (T F x = y → T G x = y) ∧ (B F x = y → B G x = y) := by
  obtain ⟨_,_,_,_,model⟩ := a.pr
  exact model.survive d reg a.display a.reg a.root hx hy

theorem Opening.at_two (a : Opening F s t m i u G k p) (v : Proper s) (d : Displays F m s)
    (reg : Regular F) (cl : Clear s) (mx : second F ∈ G.points) : p 2 = second F := by
  have up := (retained_neighbors v d reg cl a.pr a.ok a.display a.reg a.root a.coord (by decide)).1
  have top : p 1 = T F F.root := by rw [←up,←a.coord.root,a.coord.top _ (by decide)]; rfl
  have h := (a.survive d reg (a.coord.mem (by decide : 1 < 2*8)) mx).2
    (by rw [top];rfl)
  have lo := a.lo
  rw [a.coord.bottom _ (by decide),EightPairs.lower,ite_eq_right (by decide),
    ite_eq_right (by omega),ite_eq_right (by decide)] at h
  exact h

def VisitPair (F : Frame) (s : State) (P : State → State → Place → Prop) :=
  ∃ w o z, Proper w ∧ Displays F o w ∧ Clear w ∧ Projects w z ∧ Q z ∧ P w z o ∧
    LiftBound swapCost s w ∧ LiftBound swapCost w s

theorem visit_self {P : State → State → Place → Prop} (v : Proper s) (d : Displays F m s)
    (cl : Clear s) (pr : Projects s t) (q : Q t) (h : P s t m) : VisitPair F s P := by
  have r := (LiftBound.zero (Equivalent.refl s)).mono (Nat.zero_le swapCost)
  exact ⟨s,m,t,v,d,cl,pr,q,h,r,r⟩

theorem Opening.visit (a : Opening F s t m i u G k p) (v : Proper s) (d : Displays F m s)
    (cl : Clear s) {f : EightPairs.Pair} (hf : EightPairs.Candidate k f) :
    VisitPair F s (fun w z o => ∀ x, Retains s u m x → p f.1 ≠ x → p f.2 ≠ x →
      Retains w z o x) := by
  obtain ⟨w,o,z,vw,cw,e,pw,qw,all,out,back⟩ :=
    swap_projected v cl d a.pr a.ok a.base a.reg a.display a.root.symm a.lo a.hi a.coord hf
  refine ⟨w,o,z,vw,e,cw,pw,qw,?_,out,back⟩
  intro x r ax bx j h b eq
  rcases (all x (o j (!b))).mp ⟨j,b,h,eq,rfl⟩ with (⟨z,_⟩|⟨z,_⟩)|⟨j,b,h,e,_⟩
  · exact ax z.symm
  · exact bx z.symm
  · exact r j h b e

theorem Opening.free (a : Opening F s t m i u G k p) (v : Proper s) (d : Displays F m s)
    (reg : Regular F) (cl : Clear s) (r : Retains s u m x) (ok : T G x ≠ B F F.root) :
    VisitPair F s (fun w z o => Retains w z o x) := by
  have avoid (small : k = 2) (eq : x = p 2) : False := ok (eq.symm ▸ a.next v d reg cl small)
  obtain ⟨f,hf,b,c⟩ := a.coord.spare a.reg a.lo a.hi x avoid
  obtain ⟨w,o,z,vw,e,cw,pw,qw,keep,out,back⟩ := a.visit v d cl hf
  exact ⟨w,o,z,vw,e,cw,pw,qw,keep x r b c,out,back⟩

theorem lost (h : ¬ Retains s t m x) : ∃ i b, Hidden s t i ∧ m i b = x :=
  Classical.byContradiction fun no => h (fun i hi b e => no ⟨i,b,hi,e⟩)

end Qwe.Rauzy.Seven
