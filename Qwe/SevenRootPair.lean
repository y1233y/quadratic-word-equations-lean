import Qwe.SevenTargetDefs
import Qwe.RootEdge

/-! In either chosen seven-name representative the last top cell
follows the bottom head. Its opposite occurrence follows that head
in the bottom row with the opposite sign. Thus the three matching
steps from the root visit both ends of this noninitial variable. -/
namespace Qwe.Rauzy.Seven
open Diagram

variable {F : Frame} {m : Place} {t : State}

private theorem shaped (i : Bool) (a : Bare (Finite.state (rootRow i)) t) :
    ∃ (w z : Row) (y e u v : Cell),
      t.1 = w ++ [y,e] ∧ t.2 = u::v::z ∧
      y.name = u.name ∧ y.sign = u.sign ∧ e.name = v.name ∧ (!e.sign) = v.sign := by
  obtain ⟨f,b,_,_,eq⟩ := a
  let c : Nat → Bool → Cell := fun k s => ⟨f k,s != b k,[]⟩
  have top : t.1.map blankCell =
      [c 1 false,c 2 false,c 3 false,c 4 false,c 5 false] ++ [c 6 false,c 7 false] := by
    cases i <;> exact congrArg Prod.fst eq.symm
  have bot : ∃ r, t.2.map blankCell = c 6 false :: c 7 true :: r := by
    change ∃ r, (blank t).2 = _
    rw [← eq]
    cases i <;> exact ⟨_,rfl⟩
  obtain ⟨w,p,hw,_,ep⟩ := List.map_eq_append_iff.mp top
  obtain ⟨y,q,hp,hy,eq⟩ := List.map_eq_cons_iff.mp ep
  obtain ⟨e,hq,he⟩ := List.map_eq_singleton_iff.mp eq
  obtain ⟨_,bot⟩ := bot
  obtain ⟨u,r,hr,hu,bot⟩ := List.map_eq_cons_iff.mp bot
  obtain ⟨v,z,hz,hv,_⟩ := List.map_eq_cons_iff.mp bot
  rw [hp,hq] at hw
  rw [hz] at hr
  refine ⟨w,z,y,e,u,v,hw,hr,?_⟩
  simp [blankCell,c] at hy hu he hv
  simp [hy,hu,he,hv]

theorem root_pair (r : Regular F) (v : Proper t) (d : Displays F m t)
    (i : Bool) (a : Bare (Finite.state (rootRow i)) t) :
    ∃ e, Select.Other t e ∧ (names t.1).getLast? = some e ∧
      ∃ b : Bool, m e b = T F F.root ∧ m e (!b) = T F (B F (T F F.root)) := by
  obtain ⟨w,z,y,e,u,x,top,bot,yn,ys,en,es⟩ := shaped i a
  have split : names t.1 = (names w ++ [y.name]) ++ [e.name] := by simp [top,names]
  have nd := v.1.1
  rw [split] at nd
  have free : e.name ∉ names w ++ [y.name] := fun h =>
    (List.nodup_append.mp nd).2.2 _ h _ List.mem_cons_self rfl
  have other : Select.Other t e.name := by
    refine ⟨by rw [Select.Mem,split]; simp,?_,?_⟩
    · intro eq
      apply free
      rw [eq,Select.X,split]
      cases names w <;> simp
    · change e.name ≠ (names t.2).headD 0
      rw [bot,show (names (u::x::z)).headD 0 = u.name from rfl,← yn]
      exact fun eq => free (List.mem_append_right _ (List.mem_singleton.mpr eq))
  have first : T F F.root = exit m e :=
    exit_root (w := w ++ [y]) d r false (by change t.1 = _; rw [top,List.append_assoc]; rfl)
  have second : B F (exit m e) = exit m y := by
    have bi : (entry m x,exit m u,Signed.bar u.gap) ∈ F.bottom := by
      apply d.bottom.mem_iff.mp
      rw [bot]
      exact List.mem_cons_of_mem _ List.mem_cons_self
    rw [show exit m e = entry m x by rw [exit,entry,en,es],
      show exit m y = exit m u by rw [exit,exit,yn,ys]]
    exact (d.gap_perfect r true).get (List.mem_map_of_mem
      (f := fun a : Arc => (a.1,a.2.1)) bi)
  have third : T F (exit m y) = entry m e := by
    have ti : (exit m y,entry m e,y.gap) ∈ F.top := by
      apply d.top.mem_iff.mp
      rw [top,gaps_append]
      exact List.mem_append_right _ List.mem_cons_self
    exact (d.gap_perfect r false).get (List.mem_map_of_mem
      (f := fun a : Arc => (a.1,a.2.1)) ti)
  refine ⟨e.name,other,by simp [split],!e.sign,first.symm,?_⟩
  rw [first,second,third,Bool.not_not]
  rfl

end Qwe.Rauzy.Seven
