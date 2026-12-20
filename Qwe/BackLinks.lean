import Qwe.BackDefs
import Qwe.Recover

/-!
# The two partial injections in §4.4

The same construction applies to the vertex and edge partitions.
The first endpoints of the pairs exclude the prescribed exits.
Their second endpoints exclude the prescribed entries.
-/
namespace Qwe.Dual

open Qwe.Recover

structure Slots where
  points : List Nat
  entries : List Nat
  exits : List Nat
  pairs : List (Nat × Nat)
  nd : points.Nodup
  left : points.Perm (entries ++ pairs.map Prod.snd)
  right : points.Perm (exits ++ pairs.map Prod.fst)

namespace Slots

private theorem map_inj {P : Type} {ps : List P} {f : P → Nat} {x y : P}
    (nd : (ps.map f).Nodup) (mx : x ∈ ps) (my : y ∈ ps) (e : f x = f y) : x = y := by
  obtain ⟨i,hi,rfl⟩ := List.getElem_of_mem mx
  obtain ⟨j,hj,rfl⟩ := List.getElem_of_mem my
  have a : i < (ps.map f).length := by simpa
  have b : j < (ps.map f).length := by simpa
  have eq : (ps.map f)[i] = (ps.map f)[j] := by simpa only [List.getElem_map]
  have := nd.getElem_inj.mp eq
  subst j
  rfl

variable (s : Slots) {a b : Nat}

private noncomputable def next (a : Nat) : Option Nat := by
  classical
  exact if h : ∃ b, (a,b) ∈ s.pairs then some (Classical.choose h) else none

private theorem next_iff : s.next a = some b ↔ (a,b) ∈ s.pairs := by
  unfold next
  split
  next h =>
    constructor
    · intro e
      rw [← Option.some.inj e]
      exact Classical.choose_spec h
    · intro m
      have nd := (List.nodup_append.mp (s.right.nodup s.nd)).2.1
      have e := map_inj nd (Classical.choose_spec h) m rfl
      exact congrArg some (congrArg Prod.snd e)
  next h => exact ⟨by simp, fun m => False.elim (h ⟨_,m⟩)⟩

noncomputable def links : Links where
  points := s.points
  next := s.next
  closed := by
    intro x y _ h
    exact s.left.mem_iff.mpr (List.mem_append_right _ (List.mem_map_of_mem (f := Prod.snd)
      (s.next_iff.mp h)))
  unique := by
    intro x y z _ _ h g
    have nd := (List.nodup_append.mp (s.left.nodup s.nd)).2.1
    exact congrArg Prod.fst (map_inj nd (s.next_iff.mp h) (s.next_iff.mp g) rfl)

theorem go : s.links.next a = some b ↔ (a,b) ∈ s.pairs := s.next_iff

theorem source (ha : a ∈ s.entries) : Source s.links a := by
  refine ⟨s.left.mem_iff.mpr (List.mem_append_left _ ha), ?_⟩
  intro b _ h
  have d := (List.nodup_append.mp (s.left.nodup s.nd)).2.2
  exact d a ha _ (List.mem_map_of_mem (f := Prod.snd) (s.go.mp h)) rfl

theorem stop (ha : a ∈ s.exits) : s.links.next a = none := by
  cases h : s.links.next a with
  | none => rfl
  | some b =>
    have d := (List.nodup_append.mp (s.right.nodup s.nd)).2.2
    exact False.elim (d a ha _ (List.mem_map_of_mem (f := Prod.fst) (s.go.mp h)) rfl)

theorem exit (ha : a ∈ s.points) (h : s.links.next a = none) : a ∈ s.exits := by
  rcases List.mem_append.mp (s.right.mem_iff.mp ha) with h' | h'
  · exact h'
  · obtain ⟨⟨x,y⟩,m,rfl⟩ := List.mem_map.mp h'
    have eq := s.go.mpr m
    rw [h] at eq
    contradiction

theorem distinct : s.entries.Nodup := (List.nodup_append.mp (s.left.nodup s.nd)).1

end Slots

namespace Net
variable {r : Rows} {xs : List Nat} (n : Net r xs)

def starts (u : List Occ) := (u.map n.beginV).headD 0

def endsAt (u : List Occ) := (u.reverse.map n.endV).headD 0

def vertices : Slots where
  points := n.V
  entries := r.map (fun (e : List Occ × List Occ) => n.starts e.1)
  exits := r.map (fun (e : List Occ × List Occ) => n.endsAt e.1)
  pairs := n.F
  nd := n.ndV
  left := n.fib
  right := n.fie

def arrows : Slots where
  points := n.E
  entries := xs.map n.beginE
  exits := xs.map n.endE
  pairs := n.G
  nd := n.ndE
  left := n.gib
  right := n.gie

end Net
end Qwe.Dual
