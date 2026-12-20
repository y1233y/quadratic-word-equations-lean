import Qwe.PaperChordFilter

/-! §6.3, general k. One lap of the contracted circuit, starting at
the root. A leg records two consecutive edges of the circuit. Its
rows list the deleted pairs crossed along the expanded top and
bottom paths, oriented in the direction of travel. -/
namespace Qwe.Rauzy.PaperChord.Tour
open Diagram Marked

structure Leg where
  upper : Row
  mid : Point
  lower : Row
  stop : Point

abbrev Tour := List Leg

def marks : Tour → List Point
  | [] => []
  | a::l => a.mid :: a.stop :: marks l

def finish (x : Point) : Tour → Point
  | [] => x
  | a::l => finish a.stop l

def word : Tour → Row
  | [] => []
  | a::l => a.upper ++ (a.lower ++ word l)

def up : Tour → List Nat
  | [] => []
  | a::l => names a.upper ++ up l

def down : Tour → List Nat
  | [] => []
  | a::l => names a.lower ++ down l

def pins (m : Place) (w : List Nat) :=
  w.flatMap fun i => [m i false,m i true]

def joinPins (m : Place) (x y : Point) : Row → List Arc
  | [] => both x y []
  | z::w => both x (entry m z) [] ++ joinPins m (exit m z) y w

def tops (m : Place) (x : Point) : Tour → List Arc
  | [] => []
  | a::l => joinPins m x a.mid a.upper ++ tops m a.stop l

def bottoms (m : Place) : Tour → List Arc
  | [] => []
  | a::l => joinPins m a.mid a.stop a.lower ++ bottoms m l

def diagram (m : Place) (x : Point) (l : Tour) : Frame :=
  ⟨x,tops m x l,bottoms m l⟩

/-- The surviving points, in cyclic order, end at the root. All
deleted pairs have distinct endpoints outside the surviving set. -/
structure Closed (m : Place) (x : Point) (l : Tour) : Prop where
  nonempty : l ≠ []
  cycle : finish x l = x
  matching : (up l).Perm (down l)
  distinct : (marks l ++ pins m (up l)).Nodup

variable {m : Place} {x y : Point} {l : Tour}

theorem marks_length (l : Tour) : (marks l).length = 2*l.length := by
  induction l <;> simp [marks] at * <;> omega

theorem pins_length (m : Place) (ns : List Nat) : (pins m ns).length = 2*ns.length := by
  induction ns <;> simp [pins] at * <;> omega

theorem pin_mem {ns : List Nat} {p : Point} : p ∈ pins m ns ↔
    ∃ i ∈ ns, ∃ b, p = m i b := by
  simp only [pins,List.mem_flatMap,List.mem_cons,List.not_mem_nil,or_false]
  exact ⟨fun ⟨i,h,e⟩ => ⟨i,h,e.elim (fun z => ⟨false,z⟩) (fun z => ⟨true,z⟩)⟩,
    fun ⟨i,h,b,e⟩ => ⟨i,h,by cases b <;> simp [e]⟩⟩

theorem pins_nd {ns : List Nat} (h : (pins m ns).Nodup) : ns.Nodup := by
  induction ns with
  | nil => simp
  | cons i ns ih =>
    change (m i false :: m i true :: pins m ns).Nodup at h
    obtain ⟨no,d⟩ := List.nodup_cons.mp h
    exact List.nodup_cons.mpr ⟨fun a => no (List.mem_cons_of_mem _
      (pin_mem.mpr ⟨i,a,false,rfl⟩)), ih (List.nodup_cons.mp d).2⟩

private theorem ends (m : Place) (x y : Point) (w : Row) :
    ((joinPins m x y w).map Prod.fst).Perm (x::y::pins m (names w)) := by
  induction w generalizing x with
  | nil => exact .refl _
  | cons a w ih =>
    rw [List.perm_iff_count]
    intro p
    have e := (ih (exit m a)).count_eq p
    rw [joinPins,List.map_append,List.count_append,e]
    cases h : a.sign <;>
      simp [both,entry,exit,h,pins,names,List.count_cons] <;> omega

private theorem upper_points (m : Place) (x : Point) (l : Tour) :
    (finish x l :: (tops m x l).map Prod.fst).Perm (x::marks l ++ pins m (up l)) := by
  induction l generalizing x with
  | nil => exact .refl _
  | cons a l ih =>
    rw [List.perm_iff_count]
    intro p
    have h := (ih a.stop).count_eq p
    rw [finish,tops,List.map_append,List.count_cons,List.count_append,(ends ..).count_eq]
    simp [marks,up,pins,List.count_cons] at h ⊢
    omega

private theorem lower_points (m : Place) (l : Tour) :
    ((bottoms m l).map Prod.fst).Perm (marks l ++ pins m (down l)) := by
  induction l with
  | nil => exact .refl _
  | cons a l ih =>
    rw [List.perm_iff_count]
    intro p
    rw [bottoms,List.map_append,List.count_append,(ends ..).count_eq,ih.count_eq]
    simp [marks,down,pins,List.count_cons]
    omega

private theorem letters (l : Tour) : (names (word l)).Perm (up l ++ down l) := by
  induction l with
  | nil => exact .refl _
  | cons a l ih =>
    rw [List.perm_iff_count]
    intro i
    have h := ih.count_eq i
    simp [word,names,up,down] at h ⊢
    omega

namespace Closed
variable (h : Closed m x l)
include h

theorem points : (diagram m x l).points.Perm (marks l ++ pins m (up l)) := by
  have k := upper_points m x l
  rw [h.cycle] at k
  exact k.cons_inv

theorem regular : Regular (diagram m x l) := by
  have a := h.points.symm.nodup h.distinct
  have b := h.points.trans ((List.Perm.append_left _ (h.matching.flatMap_right
    (fun i => [m i false,m i true]))).trans (lower_points m l).symm)
  exact ⟨a,b.nodup a,b⟩

theorem size : (diagram m x l).points.length = 2*(l.length+(up l).length) := by
  rw [h.points.length_eq,List.length_append,marks_length,pins_length,Nat.mul_add]

theorem twice : (names (word l)).Perm (up l ++ up l) :=
  (letters l).trans (List.Perm.append_left _ h.matching.symm)

theorem mem {i : Nat} : i ∈ names (word l) ↔ i ∈ up l := by
  rw [h.twice.mem_iff,List.mem_append,or_self]

theorem index : ∃ D : Chords.Diagram (up l).length, Chart D (up l).get (word l) :=
  indexed (pins_nd (List.nodup_append.mp h.distinct).2.1) h.twice

end Closed
end Qwe.Rauzy.PaperChord.Tour
