import Qwe.PaperEndpointCount
import Qwe.SevenNonparallel

/-! §§9.3–9.4. Apply the counted Endpoint lemma of §9.2.
The cost of an exchange on the full diagram is bounded by swapCost
in each direction. -/
namespace Qwe.Rauzy.Seven
open Diagram Inversion Marked Promote
variable {F G : Frame} {s t u : State} {m : Place} {k i : Nat}
  {x y : Point} {p : Nat → Point}

private theorem one_visit (A : Endpoint.Config F) {P : State → State → Place → Prop}
    (h : Endpoint.Can A 1 (fun D => P D.s D.t D.m)) : VisitPair F A.s P := by
  obtain ⟨n,D,le,path,goal⟩ := h
  have cap : n * swapCost ≤ swapCost := by
    simpa only [Nat.one_mul] using Nat.mul_le_mul_right swapCost le
  obtain ⟨out,back⟩ := path.cost
  exact ⟨D.s,D.m,D.t,D.proper,D.display,D.clear,D.pr,D.base,goal,out.mono cap,back.mono cap⟩

theorem either_end (v : Proper s) (d : Displays F m s) (reg : Regular F)
    (cl : Clear s) (pr : Projects s t) (q : Q t) (edge : T F x = y) :
    VisitPair F s (fun w z o => Retains w z o x ∨ Retains w z o y) := by
  let A : Endpoint.Config F := ⟨s,m,t,reg,v,d,cl,pr,q⟩
  exact one_visit A (Endpoint.either_one A edge)

/-- If y is hidden but its top neighbor is retained, opening y
restores that very edge. The only obstruction is now excluded. -/
theorem free_end (v : Proper s) (d : Displays F m s) (reg : Regular F)
    (cl : Clear s) (pr : Projects s t) (q : Q t) (edge : T F y = x)
    (mx : x ∈ F.points) (nx : x ≠ F.root) (ax : x ≠ B F F.root)
    (one : Retains s t m y ∨ Retains s t m x) :
    VisitPair F s (fun w z o => Retains w z o y) := by
  let A : Endpoint.Config F := ⟨s,m,t,reg,v,d,cl,pr,q⟩
  exact one_visit A (Endpoint.free_one A edge mx nx ax one)

/-- When the root cycle consists of four points, use any point
outside it. This argument has no rank-six hypothesis. -/
theorem fix_short (v : Proper s) (d : Displays F m s) (reg : Regular F)
    (b : ClearBase s) (short : ShortRoot F) (hy : y ∈ F.points)
    (out : ¬ Connected F F.root y) : Arrange treeCost F (second F) y s := by
  have con : Connected F y (T F y) := by
    obtain ⟨⟨a,b,g⟩,edge,eq⟩ := List.mem_map.mp hy
    change a = y at eq
    subst a
    rw [T,Splice.partner_of_mem reg.top edge]
    exact .edge (List.mem_append_left _ edge)
  have ax := away v d reg (y := T F y) (fun path => out (path.trans con.symm))
  obtain ⟨t,pr,q⟩ := b.base
  let A : Endpoint.Config F := ⟨s,m,t,reg,v,d,b.clear,pr,q⟩
  obtain ⟨n,D,le,path,r⟩ :=
    (Endpoint.endpoint_lemma A hy rfl (away v d reg out) ax).2.1
  have good := short_available D.proper D.display reg D.clear short D.pr D.base out hy r
  obtain ⟨z,vz,g,g',ready⟩ := good.arrange D.proper D.clear
  obtain ⟨a,a'⟩ := path.cost
  have cap : n * swapCost ≤ swapCost + swapCost := by
    rw [←Nat.two_mul]
    exact Nat.mul_le_mul_right _ le
  refine ⟨z,vz,(a.mono cap).trans g,?_,ready⟩
  rw [treeCost,Nat.add_assoc]
  exact g'.trans (a'.mono cap)

def third (F : Frame) := T F (second F)

theorem third_info (v : Proper s) (d : Displays F m s) (reg : Regular F) (long : LongRoot F) :
    third F ∈ F.points ∧ third F ≠ F.root := by
  obtain ⟨mx,_,ax⟩ := second_point v d reg long
  have h := (d.gap_perfect reg false).closed mx
  refine ⟨h.1,fun eq => ax.2.1 ?_⟩
  exact h.2.2.symm.trans (congrArg (T F) eq)

theorem both_ends (v : Proper s) (d : Displays F m s) (reg : Regular F)
    (cl : Clear s) (pr : Projects s t) (q : Q t) (long : LongRoot F)
    (one : Retains s t m (second F) ∨ Retains s t m (third F)) :
    VisitPair F s (fun w z o => Retains w z o (second F) ∧ Retains w z o (third F)) := by
  by_cases both : Retains s t m (second F) ∧ Retains s t m (third F)
  · exact visit_self v d cl pr q both
  have need : ∃ i, Hidden s t i ∧
      (Retains s t m (second F) ∨ ∃ b, m i b = second F) ∧
      (Retains s t m (third F) ∨ ∃ b, m i b = third F) := by
    rcases one with a|a
    · obtain ⟨i,b,h,e⟩ := lost (x := third F) (fun z => both ⟨a,z⟩)
      exact ⟨i,h,.inl a,.inr ⟨b,e⟩⟩
    · obtain ⟨i,b,h,e⟩ := lost (x := second F) (fun z => both ⟨z,a⟩)
      exact ⟨i,h,.inr ⟨b,e⟩,.inl a⟩
  obtain ⟨i,hi,hx,hy⟩ := need
  obtain ⟨u,G,k,p,A⟩ := opening hi v d reg cl pr q
  have ret {z : Point} (a : Retains s t m z ∨ ∃ b, m i b = z) : Retains s u m z := by
    rcases a with h|⟨b,rfl⟩
    · exact h.mono A.sub
    · exact A.keeps v d reg pr q hi b
  have rx := ret hx
  have ry := ret hy
  obtain ⟨mx,_,ax⟩ := second_point v d reg long
  obtain ⟨my,ny⟩ := third_info v d reg long
  have mx' := rx.mem d A.display A.reg A.ok mx ax.1
  have my' := ry.mem d A.display A.reg A.ok my ny
  have edge := (A.survive d reg mx' my').1 rfl
  have two := A.at_two v d reg cl mx'
  have big : 3 ≤ k := by
    have lo := A.lo
    have ne : k ≠ 2 := by
      intro h
      have f := A.next v d reg cl h
      rw [two,edge] at f
      exact long f
    omega
  obtain ⟨f,hf,a,b,j,g⟩ := A.coord.spare_at_two A.reg big A.hi (third F)
  rw [two] at a b
  obtain ⟨w,o,z,vw,dw,cw,pw,qw,keep,go,back⟩ := A.visit v d cl hf
  exact ⟨w,o,z,vw,dw,cw,pw,qw,⟨keep _ rx a b,keep _ ry j g⟩,go,back⟩

end Qwe.Rauzy.Seven
