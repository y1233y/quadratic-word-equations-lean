import Qwe.SevenRetained
import Qwe.SevenOutside
import Qwe.EightAvoid
import Qwe.SevenTreeSize

/-! §9.5. The tree case with a root cycle longer than four points.
Clear the two specified points, then open an edge separating them.
At most three exchanges are needed on each side. -/
namespace Qwe.Rauzy.Seven
open Diagram Inversion Marked Promote
variable {F G : Frame} {s t u : State} {m : Place} {i k : Nat}
    {x y : Point} {p : Nat → Point} {l r : Parity.Tag}

def second (F : Frame) := B F (T F F.root)
def LongRoot (F : Frame) := T F (second F) ≠ B F F.root

private theorem along (reg : Regular F) (b : Bool) (a : y ∈ F.points) :
    Connected F y (partner (endpoints (F.row b)) y) := by
  obtain ⟨⟨y,z,g⟩,arc,rfl⟩ := List.mem_map.mp ((reg.row_support b).mem_iff.mpr a)
  rw [Splice.partner_of_mem (reg.row_nodup b) arc]
  cases b
  · exact .edge (List.mem_append_left _ arc)
  · exact .edge (List.mem_append_right _ arc)

open Forest
private theorem large_cycle (v : Proper s) (d : Displays F m s) (reg : Regular F)
    (long : LongRoot F) (hr : F.root ∈ F.points) : 5 ≤ 2*half F F.root := by
  classical
  obtain ⟨m2,h2,n20,n21,n2b⟩ := second_point v d reg long
  have h1 : Connected F F.root (T F F.root) := along reg false hr
  have hb : Connected F F.root (B F F.root) := along reg true hr
  have h3 : Connected F F.root (T F (second F)) := h2.trans (along reg false m2)
  have a : T F F.root ∈ F.points ∧ T F F.root ≠ F.root ∧ T F (T F F.root) = F.root :=
    (d.gap_perfect reg false).closed hr
  have b : B F F.root ∈ F.points ∧ B F F.root ≠ F.root ∧ B F (B F F.root) = F.root :=
    (d.gap_perfect reg true).closed hr
  have c : T F (second F) ∈ F.points ∧ T F (second F) ≠ second F ∧ T F (T F (second F)) = second F :=
    (d.gap_perfect reg false).closed m2
  have n10 := a.2.1
  have nb0 := b.2.1
  have n1b : T F F.root ≠ B F F.root := fun eq => n20 ((congrArg (B F) eq).trans b.2.2)
  have n30 : T F (second F) ≠ F.root := fun eq => n21 (c.2.2.symm.trans (congrArg (T F) eq))
  have n31 : T F (second F) ≠ T F F.root := fun eq =>
    n20 (c.2.2.symm.trans ((congrArg (T F) eq).trans a.2.2))
  let five := [T F (second F),second F,T F F.root,B F F.root,F.root]
  have nd : five.Nodup := by
    simp [five, c.2.1, n30, n31, show T F (second F) ≠ B F F.root from long,
      show second F ≠ F.root from n20,show second F ≠ T F F.root from n21,
      show second F ≠ B F F.root from n2b,n10,n1b,nb0]
  rw [← (cycle_size d reg hr).1,List.countP_eq_length_filter]
  change five.length ≤ _
  apply nd.length_le_of_subset
  intro z hz
  simp only [five,List.mem_cons,List.not_mem_nil,or_false] at hz
  simp only [List.mem_filter,decide_eq_true_eq]
  rcases hz with rfl|rfl|rfl|rfl|rfl
  · exact ⟨c.1,h3⟩
  · exact ⟨m2,h2⟩
  · exact ⟨a.1,h1⟩
  · exact ⟨b.1,hb⟩
  · exact ⟨hr,.self _⟩

private theorem long_projection (v : Proper s) (d : Displays F m s) (reg : Regular F)
    (cl : Clear s) (pr : Projects s t) (q : Q t) (six : mu s = 6) (long : LongRoot F)
    (pu : Projects s u) (vu : Proper u) (sub : names t.1 ⊆ names u.1)
    (e : Displays G m u) (rg : Regular G) (root : G.root = F.root)
    (gr : G.root ∈ G.points) (up : T G G.root = T F F.root) : LongRoot G := by
  classical
  intro short
  have ne : s.1 ≠ [] := by
    obtain ⟨_,_,_,_,h,_,_⟩ := v.2.1
    change names s.1 = _ at h
    intro nil
    rw [nil] at h
    contradiction
  have fr : F.root ∈ F.points :=
    ((auxiliary_support m F.root ne).trans (d.top.map Prod.fst)).mem_iff.mp List.mem_cons_self
  let es := (names s.1).filter (fun j => decide (j ∉ names u.1))
  have nd : es.Nodup := List.Pairwise.filter _ v.1.1
  have hid (j) : j ∈ es ↔ Hidden s u j := by simp [es,Hidden]
  have child (j) (h : j ∈ es) : Hidden s t j :=
    ⟨((hid j).mp h).1,fun a => ((hid j).mp h).2 (sub a)⟩
  obtain ⟨_,_,_,low⟩ := subforest v d reg pr q six nd child fr
  have high := large_cycle v d reg long fr
  suffices points F m es F.root ≤ 4 + 2*removed F m es F.root by omega
  let lost := es.filter fun j => decide (C F m es F.root (m j false))
  let four := [G.root,T G G.root,B G G.root,B G (T G G.root)]
  let pins := fun j => [m j false,m j true]
  have len (l : List Nat) : (l.flatMap pins).length = 2*l.length := by
    induction l <;> simp_all only [List.flatMap_cons,List.length_append,List.length_cons,
      List.flatMap_nil,List.length_nil,Nat.mul_zero,Nat.mul_succ,pins] <;> omega
  have eq : (four ++ lost.flatMap pins).length = 4 + 2*removed F m es F.root := by
    rw [List.length_append,len,removed,List.countP_eq_length_filter]; rfl
  have cu := (pu.embedding v vu).pull_clear vu cl
  obtain ⟨w,pw,qw,perm⟩ := recover_Q vu cu q ((pr.embedding v q.1).factor (pu.embedding v vu) sub)
  have a : T G G.root ∈ G.points ∧ T G G.root ≠ G.root ∧ T G (T G G.root) = G.root :=
    (e.gap_perfect rg false).closed gr
  obtain ⟨j,hj,b,hb⟩ := (point_cases e a.1).resolve_left a.2.1
  rw [←eq,points,List.countP_eq_length_filter]
  apply List.Nodup.length_le_of_subset (List.Pairwise.filter _ reg.top)
  intro z hz
  obtain ⟨mem,path⟩ := List.mem_filter.mp hz
  have path := of_decide_eq_true path
  rcases point_cases d mem with rfl|⟨i,hi,c,rfl⟩
  · exact List.mem_append_left _ (root ▸ List.mem_cons_self : F.root ∈ four)
  by_cases keep : i ∈ names u.1
  · apply List.mem_append_left
    apply short_component e rg gr short
    refine .trans (along rg false gr) ?_
    change Connected G (T G G.root) (m i c)
    rw [hb]
    apply (component_iff v d reg pr q six pu vu e rg pw qw perm hj keep).mpr
    have adj : Connected F F.root (T F F.root) := along reg false fr
    rw [←up,hb] at adj
    refine .trans (.cycle adj.symm) ?_
    have same : (fun j => j ∈ es) = Hidden s u := funext fun j => propext (hid j)
    unfold C at path
    rwa [same] at path
  apply List.mem_append_right
  have h := (hid i).mpr ⟨hi,keep⟩
  refine List.mem_flatMap.mpr ⟨i,List.mem_filter.mpr ⟨h,decide_eq_true ?_⟩,?_⟩
  · cases c
    · exact path
    · exact path.trans (.symm (.pair h))
  · cases c <;> simp [pins]

theorem second_kept (v : Proper s) (d : Displays F m s) (reg : Regular F)
    (cl : Clear s) (pr : Projects s t) (q : Q t) (six : mu s = 6) (long : LongRoot F)
    (pu : Projects s u) (vu : Proper u) (sub : names t.1 ⊆ names u.1)
    (e : Displays G m u) (rg : Regular G) (root : G.root = F.root)
    (c : EightPairs.Coordinates G 8 k p) (lo : 2 ≤ k) (hx : second F ∈ G.points) :
    p 2 = second F ∧ 3 ≤ k := by
  obtain ⟨up,dn⟩ := retained_neighbors v d reg cl pu vu e rg root c (by decide)
  have top : p 1 = T F F.root := by rw [←up,←c.root,c.top _ (by decide)]; rfl
  have at1 : p 1 ∈ G.points := c.mem (by decide)
  have two : p 2 = second F := by
    obtain ⟨_,_,_,_,model⟩ := pu
    have eq := (model.survive d reg e rg root at1 hx).2
      (show B F (p 1) = second F by rw [top]; rfl)
    rw [c.bottom _ (by decide),EightPairs.lower,ite_eq_right (by decide),ite_eq_right (by omega),
      ite_eq_right (by decide)] at eq
    exact eq
  refine ⟨two,?_⟩
  by_cases h : k = 2
  · subst k
    have short : T G (B G (T G G.root)) = B G G.root := by
      rw [←c.root,c.top _ (by decide),c.bottom _ (by decide),c.top _ (by decide),c.bottom _ (by decide)]
      rfl
    exact False.elim (long_projection v d reg cl pr q six long pu vu sub e rg root
      (c.root ▸ c.mem (by decide)) up short)
  · omega

private theorem retained_after {w z : State} {o : Place} {a b : Point}
    (h : ∀ x y, Hides w z o x y ↔ EitherOrder x y a b ∨ Hides s u m x y)
    (r : Retains s u m x) (ax : a ≠ x) (bx : b ≠ x) : Retains w z o x := by
  intro i hi j eq
  rcases (h x (o i (!j))).mp ⟨i,j,hi,eq,rfl⟩ with (⟨e,_⟩|⟨e,_⟩)|⟨i,j,hid,ex,_⟩
  · exact ax e.symm
  · exact bx e.symm
  · exact r i hid j ex

private theorem replace_one (v : Proper s) (d : Displays F m s) (reg : Regular F)
    (cl : Clear s) (pr : Projects s t) (q : Q t) (six : mu s = 6) (long : LongRoot F)
    (hid : Hidden s t i) (hit : ∃ b, m i b = y)
    (keep : Retains s t m (second F) ∨ y = second F) :
    ∃ w o z, Proper w ∧ Displays F o w ∧ Clear w ∧ Projects w z ∧ Q z ∧
      Retains w z o (second F) ∧ Retains w z o y ∧
      LiftBound swapCost s w ∧ LiftBound swapCost w s := by
  obtain ⟨u,G,k,p,pu,vu,bu,ns,rg,e,root,_,lo,hi,c,all⟩ := hid.exchange v cl pr q reg d
  have sub : names t.1 ⊆ names u.1 := fun _ a => ns.mem_iff.mpr (List.mem_cons_of_mem _ a)
  have keepY : Retains s u m y := by
    obtain ⟨b,rfl⟩ := hit
    intro j h a eq
    have jhit : Hidden s t j := ⟨h.1,fun h' => h.2 (sub h')⟩
    have same := (jhit.pin_inj v pr q.1 d reg hid.1 eq).1
    exact h.2 (same.symm ▸ ns.mem_iff.mpr List.mem_cons_self)
  have keepX : Retains s u m (second F) := by
    rcases keep with h|rfl
    · exact h.mono sub
    · exact keepY
  obtain ⟨mx,_,ax⟩ := second_point v d reg long
  obtain ⟨two,big⟩ := second_kept v d reg cl pr q six long pu vu sub e rg root c lo
    (keepX.mem d e rg vu mx ax.1)
  obtain ⟨f,hf,a,b,j,h⟩ := c.spare_at_two rg big hi y
  rw [two] at a b
  obtain ⟨w,o,z,vw,cw,dw,pw,qz,hid',go,back⟩ := all f hf
  exact ⟨w,o,z,vw,dw,cw,pw,qz,retained_after hid' keepX a b,
    retained_after hid' keepY j h,go,back⟩

theorem keep_second (v : Proper s) (d : Displays F m s) (reg : Regular F)
    (cl : Clear s) (pr : Projects s t) (q : Q t) (six : mu s = 6) (long : LongRoot F)
    (y : Point) (keep : Retains s t m (second F) ∨ y = second F) :
    ∃ w o z, Proper w ∧ Displays F o w ∧ Clear w ∧ Projects w z ∧ Q z ∧
      Retains w z o (second F) ∧ Retains w z o y ∧
      LiftBound swapCost s w ∧ LiftBound swapCost w s := by
  by_cases h : Retains s t m y
  · have a : Retains s t m (second F) := keep.elim id (fun eq => eq ▸ h)
    have zero := (LiftBound.zero (Equivalent.refl s)).mono (Nat.zero_le swapCost)
    exact ⟨s,m,t,v,d,cl,pr,q,a,h,zero,zero⟩
  have cut : ∃ i, Hidden s t i ∧ ∃ b, m i b = y := by
    apply Classical.byContradiction
    intro no
    exact h (fun i hi b eq => no ⟨i,hi,b,eq⟩)
  obtain ⟨i,hid,hit⟩ := cut
  exact replace_one v d reg cl pr q six long hid hit keep

def treeCost := swapCost + swapCost + swapCost

/-- §9.5. If (2,t) is already in J, fix it immediately. -/
theorem Hides.fix (h : Hides s t m x y) (v : Proper s) (d : Displays F m s)
    (cl : Clear s) (pr : Projects s t) (q : Q t) :
    AtPair F x y s := by
  obtain ⟨i,b,hid,rfl,rfl⟩ := h
  exact hid.atPair v cl pr q d b

/-- Prepare the specified pair from one side of the comparison. -/
theorem arrange_tree (v : Proper s) (d : Displays F m s) (reg : Regular F)
    (b : ClearBase s) (six : mu s = 6) (long : LongRoot F)
    (hy : y ∈ F.points) (out : ¬ Connected F F.root y) :
    Arrange treeCost F (second F) y s := by
  obtain ⟨t,pr,q⟩ := b.base
  by_cases fixed : Hides s t m (second F) y
  · exact (fixed.fix v d b.clear pr q).arrange v
  obtain ⟨u,n,_,vu,du,cu,pu,qu,rx,_,a,a'⟩ :=
    keep_second v d reg b.clear pr q six long (second F) (.inr rfl)
  have first : mu u = 6 := (invariant (.edge v vu (a.cost v.1))).symm.trans six
  obtain ⟨w,o,_,vw,dw,cw,pw,qw,rx',ry,f,f'⟩ :=
    keep_second vu du reg cu pu qu first long y (.inl rx)
  have last : mu w = 6 := (invariant (.edge vu vw (f.cost vu.1))).symm.trans first
  obtain ⟨mx,hx,ax⟩ := second_point v d reg long
  have diff : ¬ Connected F (second F) y := fun h => out (hx.trans h)
  have ok := across_tree vw dw reg cw pw qw last mx hy ax (away v d reg out) diff rx' ry
  obtain ⟨z,vz,g,g',ready⟩ := ok.arrange vw cw
  exact ⟨z,vz,(a.trans f).trans g,(g'.trans f').trans a',ready⟩

theorem tree_step {n : Place} (c : PairOn l r s t) (reg : Regular F)
    (ds : Displays F m s) (dt : Displays F n t) (a : ClearBase s) (b : ClearBase t)
    (six : mu s = 6) (six' : mu t = 6) (long : LongRoot F) (large : 7 < s.1.length) :
    Smaller treeCost s t := by
  obtain ⟨y,hy,out⟩ := outside_point c.first ds reg six large
  exact (arrange_tree c.first ds reg a six long hy out).smaller
    (arrange_tree c.second dt reg b six' long hy out) c reg

end Qwe.Rauzy.Seven
