import Qwe.InversionDefs

/-! A full principal matrix solves every system on its indices.
Represent each possible assignment once up to restriction to those
indices. Injectivity of the matrix on these assignments then implies
surjectivity by counting. -/
namespace Qwe.Rauzy.Inversion

variable {M : Matrix} {p : List Nat}

private def setBit (i : Nat) (b : Bool) (x : Bits) : Bits :=
  fun j => if j = i then b else x j

private def allBits : List Nat → List Bits
  | [] => [fun _ => false]
  | i :: p => (allBits p).map (setBit i false) ++ (allBits p).map (setBit i true)

private theorem covers (p : List Nat) (x : Bits) :
    p.map x ∈ (allBits p).map (fun y => p.map y) := by
  induction p with
  | nil => exact List.mem_cons_self
  | cons i p ih =>
    obtain ⟨y,m,eq⟩ := List.mem_map.mp ih
    have hit : setBit i (x i) y ∈ allBits (i::p) := by
      cases a : x i
      · exact List.mem_append_left _ (List.mem_map_of_mem m)
      · exact List.mem_append_right _ (List.mem_map_of_mem m)
    apply List.mem_map.mpr
    refine ⟨_,hit,List.map_congr_left ?_⟩
    intro j mj
    by_cases e : j = i
    · simp [setBit,e]
    · exact (ite_eq_right e).trans (List.map_inj_left.mp eq j
        ((List.mem_cons.mp mj).resolve_left e))

private def apart (p : List Nat) (x y : Bits) := ∃ j ∈ p, x j ≠ y j

private theorem diverse (nd : p.Nodup) : (allBits p).Pairwise (apart p) := by
  induction p with
  | nil => exact List.pairwise_singleton ..
  | cons i p ih =>
    obtain ⟨fresh,tail⟩ := List.nodup_cons.mp nd
    have within (b : Bool) : ((allBits p).map (setBit i b)).Pairwise (apart (i :: p)) := by
      apply List.Pairwise.map _ _ (ih tail)
      rintro x y ⟨j,m,diff⟩
      have ne : j ≠ i := fun e => fresh (e ▸ m)
      exact ⟨j,List.mem_cons_of_mem _ m,by simpa [setBit,ne]⟩
    refine List.pairwise_append.mpr ⟨within false,within true,?_⟩
    intro x mx y my
    obtain ⟨u,_,rfl⟩ := List.mem_map.mp mx
    obtain ⟨w,_,rfl⟩ := List.mem_map.mp my
    exact ⟨i,List.mem_cons_self,by simp [setBit]⟩

theorem dot_add (M : Matrix) (p : List Nat) (x y : Bits) (i : Nat) :
    dot M p (fun j => x j ^^ y j) i = (dot M p x i ^^ dot M p y i) := by
  induction p with
  | nil => rfl
  | cons a p ih =>
    unfold dot at ih ⊢
    rw [Chords.parity,Chords.parity,Chords.parity,ih,Bool.and_xor_distrib_left,
      Bool.xor_assoc,Bool.xor_left_comm (M i a && y a),Bool.xor_assoc]

theorem Full.solve (base : Full M p) (nd : p.Nodup) (x : Bits) :
    ∃ y : Bits, ∀ i ∈ p, dot M p y i = x i := by
  let domain := (allBits p).map (fun y => p.map y)
  let image := (allBits p).map (fun y => p.map (dot M p y))
  have sub : image ⊆ domain := by
    intro w m
    obtain ⟨y,_,rfl⟩ := List.mem_map.mp m
    exact covers p _
  have uniq : image.Nodup := by
    apply List.Pairwise.map _ _ (diverse nd)
    rintro u w ⟨j,m,diff⟩ eq
    have ker : Kernel M p (fun i => u i ^^ w i) := by
      intro i hi
      rw [dot_add,List.map_inj_left.mp eq i hi,Bool.xor_self]
    have same := base _ ker j m
    have cancel (a b : Bool) : (a ^^ b) = false → a = b := by cases a <;> cases b <;> decide
    exact diff (cancel _ _ same)
  have hit : p.map x ∈ image := by
    apply Classical.byContradiction
    intro miss
    have inc : p.map x :: image ⊆ domain := by
      intro a ma
      rcases List.mem_cons.mp ma with rfl | mem
      · exact covers p x
      · exact sub mem
    have len := (List.nodup_cons.mpr ⟨miss,uniq⟩).length_le_of_subset inc
    simp [image,domain] at len
    omega
  obtain ⟨y,_,eq⟩ := List.mem_map.mp hit
  exact ⟨y,List.map_inj_left.mp eq⟩

end Qwe.Rauzy.Inversion
