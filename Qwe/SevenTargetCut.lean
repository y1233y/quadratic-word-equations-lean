import Qwe.SevenTargetDefs
import Qwe.PromoteEmb
import Qwe.PaperCycleWalk
import Qwe.PaperChordDirection

/-! Deleting the last upper name of either root representative
gives a clear six-name projection with one cycle and a same-direction pair. -/
namespace Qwe.Rauzy.Seven
open Finite Select Promote PaperChord

variable {s t : State}

private theorem same_direction (i : Bool) : Twisted (state (sixRow i)) := by
  have certify {u : State} {j : Nat} (p : Check.shape u j 5 = true)
      (e : Check.extra u j 5 2 = true) (h : Same u j 5 2) : Twisted u :=
    ⟨j,5,2,Check.shape_ok p,(Check.extra_ok e).1,(Check.extra_ok e).2.1,
      (Check.extra_ok e).2.2,h⟩
  cases i
  · apply certify (j := 4) <;> first | decide +kernel | unfold Same Select.Neg; decide +kernel
  · apply certify (j := 3) <;> first | decide +kernel | unfold Same Select.Neg; decide +kernel

open Diagram in
private def pin : Place := Diagram.place (1,false) (6,false)
open Diagram in
private def graph (i : Bool) : Frame :=
  ⟨none, gaps pin none (state (sixRow i)).1, gaps pin none (state (sixRow i)).2⟩

open Diagram in
private def walk (i : Bool) : List Point :=
  let e (j : Nat) : Point := some (j,false)
  let f (j : Nat) : Point := some (j,true)
  if i then [f 6,e 4,f 3,f 4,e 5,e 1,f 5,f 2,e 3,e 2,f 1]
  else [f 6,f 4,e 5,e 1,f 5,f 2,e 3,e 4,f 3,e 2,f 1]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1400000 in
private theorem six_cycle (i : Bool) (v : Proper (state (sixRow i))) :
    Marked.cycles (state (sixRow i)) = 1 := by
  have d : Diagram.Displays (graph i) pin (state (sixRow i)) :=
    ⟨by cases i <;> rfl,.refl _,.refl _⟩
  have r : Diagram.Regular (graph i) := by
    constructor <;> cases i <;> decide +kernel
  apply CycleWalk.one v d r none (walk i) <;> cases i <;> decide +kernel

private theorem ready_ne {w : Row} {j e : Nat} (head : (names w).head? = some j) (ne : j ≠ e) :
    Plus.Ready (fun i => i != e) w := by
  cases w with
  | nil => contradiction
  | cons x u =>
    have eq : x.name = j := Option.some.inj head
    exact ⟨x,u,rfl,by simp [eq,ne]⟩

private theorem delete_root (i : Bool) (a : Bare (state (rootRow i)) t)
    (e : Nat) (le : (names t.1).getLast? = some e) :
    Plus.Ready (fun x => x != e) t.1 ∧ Plus.Ready (fun x => x != e) t.2 ∧
      Bare (state (sixRow i)) (restrictTo (fun x => x != e) t) := by
  obtain ⟨f,d,hf,sf,eq⟩ := a
  rw [blank_state] at eq
  have upper : names t.1 = (names (state (rootRow i)).1).map f := by
    have h := congrArg (fun s : State => names s.1) eq
    simp only [rename,names_paint,blank] at h
    simpa [names,List.map_map,Function.comp_def,blankCell] using h.symm
  have lower : names t.2 = (names (state (rootRow i)).2).map f := by
    have h := congrArg (fun s : State => names s.2) eq
    simp only [rename,names_paint,blank] at h
    simpa [names,List.map_map,Function.comp_def,blankCell] using h.symm
  rw [upper] at le
  have last : f 7 = e := by
    apply Option.some.inj
    cases i <;> exact le
  subst e
  refine ⟨ready_ne (j := f 1) ?_ (fun h => (by decide : 1 ≠ 7) (hf _ _ h)),
    ready_ne (j := f 6) ?_ (fun h => (by decide : 6 ≠ 7) (hf _ _ h)),?_⟩
  · rw [upper]; cases i <;> rfl
  · rw [lower]; cases i <;> rfl
  · rw [Bare,blank_state,blank_restrictTo,←eq]
    have del : state (sixRow i) = restrictTo (fun x => x != 7) (state (rootRow i)) := by
      cases i <;> rfl
    have row (u : Row) :
        (u.filter (fun x => x.name != 7)).map (paint f d) =
          (u.map (paint f d)).filter (fun x => x.name != f 7) := by
      rw [List.filter_map]
      apply congrArg (List.map _)
      refine List.filter_congr ?_
      intro x _
      apply Bool.eq_iff_iff.mpr
      simp [paint,show f x.name = f 7 ↔ x.name = 7 from ⟨hf _ _,congrArg f⟩]
    rw [del]
    exact ⟨f,d,hf,sf,Prod.ext (row _) (row _)⟩

theorem root_cut (v : Proper t) (i : Bool) (a : Bare (state (rootRow i)) t) (e : Nat)
    (le : (names t.1).getLast? = some e) :
    ∃ u, Marked.Projects t u ∧ Proper u ∧
      names u.1 = (names t.1).filter (fun x => x != e) ∧ u.1.length = 6 ∧
      Marked.cycles u = 1 ∧ Clear u ∧ Twisted u := by
  obtain ⟨top,bot,h⟩ := delete_root i a e le
  obtain ⟨u,d,m⟩ := Projection.project _ v.1 v.2.1 top bot
  have eq : Bare (state (sixRow i)) u := by
    rw [Bare,m.blank_restrict] at h
    exact h
  have back : Bare u (state (sixRow i)) := Equivalent.symm eq
  have ir : Irred (state (sixRow i)) := Finite.irred (by cases i <;> decide)
  have small : Proper (state (sixRow i)) := ⟨back.valid m.valid,back.distinct m.distinct,ir⟩
  have vu : Proper u := ⟨m.valid,m.distinct,eq.irred ir⟩
  obtain ⟨_,num⟩ := Numbering.of_bare small.1 eq
  have len : u.1.length = 6 := by
    have n := Equivalent.length back
    rw [blank_state,Finite.size] at n
    have l : (sixRow i).length = 6 := by cases i <;> rfl
    simpa [blank,l] using n
  exact ⟨u,⟨_,d,top,bot,m⟩,vu,m.left,len,
    (bare_cycles small vu eq).symm.trans (six_cycle i small),
    NumberedClear small num (Check.clear_ok (by cases i <;> decide)),
    (same_direction i).embed small (Emb.numbered num small)⟩

end Qwe.Rauzy.Seven
