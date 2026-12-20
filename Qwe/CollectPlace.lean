import Qwe.CollectLeg
import Qwe.SevenRaise

/-! The new five directed pairs on the same points. The two orders of
the gaps change by (1,3,-2,4,5) and (1,-3,2,4,5) respectively. -/
namespace Qwe.Rauzy.Near.Collect
open Diagram

def relocate (m : Place) (i : Nat) : Place := fun j b =>
  if j = 2 then (if b then m 2 true else m i false)
  else if j = 3 then (if b then m 3 true else m i true)
  else if j = i then (if b then m 2 false else m 3 false)
  else m j b

def frame (m : Place) (root : Point) (i : Nat) : Frame :=
  ⟨root,gaps m root (outer i).1,gaps m root (outer i).2⟩

private theorem step_top (a b c d : Point) (g h : Signed.Row)
    (w : List Arc) :
    (both a b h ++ (both c d (Signed.bar g) ++ w)).Perm
      (both d c g ++ (both a b h ++ w)) :=
  (List.Perm.append_left _ ((both_reverse d c g).append_right w)).trans
    (List.perm_append_comm_assoc _ _ _)

private theorem step_bottom (a b c d : Point) (g h : Signed.Row) (w : List Arc) :
    (both a b (Signed.bar g) ++ (both c d h ++ w)).Perm
      (both c d h ++ (both b a g ++ w)) :=
  ((both_reverse b a g).append_right _).trans (List.perm_append_comm_assoc _ _ _)

variable {i : Nat} {S : Slots} {F : Frame} {m : Place} {z : Bool} {u v w : Row}

theorem position (h : free i) (r : Point) (meet : m 0 false = m 4 false) :
    Displays (frame m r i) (relocate m i) (center i) := by
  obtain ⟨h0,h2,h3,h4⟩ := h
  constructor
  · change relocate m i 0 false = relocate m i 4 false
    simp [relocate,Ne.symm h0,Ne.symm h4,meet]
  · simp only [center,frame,outer,up,initial,entry,exit,gaps,Bool.not_false,Bool.not_true]
    simp only [relocate,Ne.symm h0,Ne.symm h4,h2,h3,show 0 ≠ 2 by decide,
      show 0 ≠ 3 by decide,show 4 ≠ 2 by decide,show 4 ≠ 3 by decide,show 3 ≠ 2 by decide,
      ↓reduceIte,Bool.false_eq_true]
    apply List.Perm.append_left
    exact step_top _ _ _ _ [(.con 1,false)] _ _
  · simp only [center,frame,outer,up,initial,entry,exit,gaps,Bool.not_false,Bool.not_true]
    simp only [relocate,Ne.symm h0,Ne.symm h4,h2,h3,show 0 ≠ 2 by decide,
      show 0 ≠ 3 by decide,show 4 ≠ 2 by decide,show 4 ≠ 3 by decide,show 3 ≠ 2 by decide,
      ↓reduceIte,Bool.false_eq_true]
    apply List.Perm.append_left
    exact step_bottom _ _ _ _ [(.con 7,false)] _ _

theorem fresh (v : Valid (start i S)) (r : Collect.r S.a = q true) : i ≠ 1 := by
  have nd := ((blank_valid (start i S)).mpr v).1
  simp only [Collect.r,q,ite_true] at r
  simp only [start,seg,blank,names,List.map_cons,List.map_append,r,Z,blankCell,
    List.cons_append,List.nil_append,List.nodup_cons,List.mem_cons,not_or] at nd
  grind

theorem placement (v : Valid (start i S)) (h : free i) (d : Displays F m (start i S)) :
    ∃ n, Displays F n (finish i S) ∧ m 0 false = n 0 false ∧ (i ≠ 1 → n 1 true = m 1 true) := by
  have meet : m 0 false = m 4 false := d.meet
  have small : Displays (frame m F.root i) m (outer i) := ⟨meet,.rfl,.rfl⟩
  have big := valid v
  rw [←source] at d
  rw [←target] at big ⊢
  obtain ⟨n,u,ins,out⟩ := Seven.raise_pair small (position h _ meet)
    d (costs h).2.2.2 big rfl
  refine ⟨_,u,?_,?_⟩
  · rw [ins 0 (by simp [names,center,up])]
    simp [relocate,Ne.symm h.1]
  · intro hi
    rw [out 1 (by simp [names,center,up,Ne.symm hi])]

theorem preserve {v' : Row} (v : Valid (start i S)) (h : free i) (l : Shape S z u v' w) :
    Leg z 8 (start i S) (finish i S) := by
  obtain ⟨go,back⟩ := exchange h v
  refine ⟨go,back.mono (by decide),?_⟩
  intro F m d
  obtain ⟨n,u,a,b⟩ := placement v h d
  refine ⟨n,u,a,?_⟩
  intro hz
  exact b (fresh v (hz ▸ l.a))

end Qwe.Rauzy.Near.Collect
