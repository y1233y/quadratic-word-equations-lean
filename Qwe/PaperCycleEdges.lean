import Qwe.PaperDiagramCount

/-! §§9.2, 9.5, 11.3. Contracting a pair can combine only the
components that meet its two ends. Count on the original points,
adding an undirected edge for each pair that will be deleted. -/
namespace Qwe.Rauzy.Seven
open Diagram Marked

inductive Joined (F : Frame) (m : Place) (A : Nat → Prop) : Point → Point → Prop where
  | cycle {x y} : Connected F x y → Joined F m A x y
  | pair {e} : A e → Joined F m A (m e false) (m e true)
  | symm {x y} : Joined F m A x y → Joined F m A y x
  | trans {x y z} : Joined F m A x y → Joined F m A y z → Joined F m A x z

def Hidden (s t : State) (i : Nat) : Prop := i ∈ names s.1 ∧ i ∉ names t.1

namespace Joined
variable {F : Frame} {m : Place} {A B : Nat → Prop} {x y z : Point} {e : Nat}
theorem refl (x : Point) : Joined F m A x x := .cycle (.self _)

theorem map (p : Joined F m A x y) (h : ∀ i, A i → Joined F m B (m i false) (m i true)) :
    Joined F m B x y := by
  induction p with
  | cycle c => exact .cycle c
  | pair a => exact h _ a
  | symm _ ih => exact ih.symm
  | trans _ _ u v => exact u.trans v

theorem empty (p : Joined F m A x y) (no : ∀ i, ¬A i) : Connected F x y := by
  induction p with
  | cycle c => exact c
  | pair a => exact False.elim (no _ a)
  | symm _ ih => exact ih.symm
  | trans _ _ u v => exact u.trans v

/-- In the absence of an old path, the two old components meet
opposite ends of the single new edge. -/
theorem split (p : Joined F m A x y) (h : ∀ i, A i → i = e ∨ B i) :
    Joined F m B x y ∨ ∃ b, Joined F m B x (m e b) ∧ Joined F m B (m e (!b)) y := by
  induction p with
  | cycle c => exact .inl (.cycle c)
  | pair a =>
    rcases h _ a with rfl|g
    · exact .inr ⟨false,refl _,refl _⟩
    exact .inl (.pair g)
  | symm _ ih =>
    rcases ih with c|⟨b,c,d⟩
    · exact .inl c.symm
    exact .inr ⟨!b,d.symm,by rw [Bool.not_not]; exact c.symm⟩
  | trans _ _ u v =>
    rcases u with c|⟨b,c,d⟩ <;> rcases v with a|⟨k,a,g⟩
    · exact .inl (c.trans a)
    · exact .inr ⟨k,c.trans a,g⟩
    · exact .inr ⟨b,c,d.trans a⟩
    · cases b <;> cases k
      · exact .inr ⟨false,c,g⟩
      · exact .inl (c.trans g)
      · exact .inl (c.trans g)
      · exact .inr ⟨true,c,g⟩

end Joined

namespace Deletion
variable {F : Frame} {m : Place} {A : Nat → Prop} {x y : Point} {e : Nat}
open scoped Classical

/-- Components on the original point set after identifying the two ends
of each pair. For a general projection the reconnected cycles can split
these components, but never join two different components. -/
noncomputable def blocks (F : Frame) (m : Place) (A : Nat → Prop) :=
  (F.points.map (Joined F m A)).eraseDups

theorem block_mem {p : Point → Prop} : p ∈ blocks F m A ↔
    ∃ x ∈ F.points, Joined F m A x = p := by
  rw [blocks,List.mem_eraseDups,List.mem_map]

theorem same_block : Joined F m A x = Joined F m A y ↔ Joined F m A x y := by
  constructor
  · intro eq
    rw [eq]
    exact .refl _
  · intro c
    exact funext fun z => propext ⟨fun h => c.symm.trans h,fun h => c.trans h⟩

theorem distinct (F : Frame) (m : Place) (A : Nat → Prop) : (blocks F m A).Nodup := by
  suffices ∀ u : List (Point → Prop), u.eraseDups.Nodup from this _
  intro u
  induction j : u.length using Nat.strongRecOn generalizing u with
  | ind j ih =>
    cases u with
    | nil => exact .nil
    | cons x u =>
      rw [List.eraseDups_cons,List.nodup_cons]
      refine ⟨?_,ih _ ?_ _ rfl⟩
      · intro h
        have ne := (List.mem_filter.mp (List.mem_eraseDups.mp h)).2
        simp at ne
      · have bound := List.length_filter_le (fun a => !(a == x)) u
        simp at j
        omega

/-- Count by a relation between two finite partitions. -/
theorem compare {α : Type} {l r : List α} (R : α → α → Prop)
    (nd : l.Nodup) (total : ∀ p ∈ l, ∃ q ∈ r, R p q)
    (unique : ∀ p ∈ l, ∀ p' ∈ l, ∀ q, R p q → R p' q → p = p') :
    l.length ≤ r.length := by
  induction l generalizing r with
  | nil => simp
  | cons p l ih =>
    obtain ⟨q,hq,a⟩ := total _ List.mem_cons_self
    obtain ⟨out,rest⟩ := List.nodup_cons.mp nd
    have h := ih (r := r.erase q) rest (by
      intro z hz
      obtain ⟨w,hw,b⟩ := total _ (List.mem_cons_of_mem _ hz)
      have ne : w ≠ q := by
        intro e
        subst w
        have eq := unique z (List.mem_cons_of_mem _ hz) p List.mem_cons_self q b a
        exact out (eq ▸ hz)
      exact ⟨_,(List.mem_erase_of_ne ne).mpr hw,b⟩)
      (fun _ h _ k => unique _ (List.mem_cons_of_mem _ h) _ (List.mem_cons_of_mem _ k))
    rw [List.length_erase_of_mem hq] at h
    have := List.length_pos_of_mem hq
    rw [List.length_cons]
    omega

abbrev Along (F : Frame) (m : Place) (js : List Nat) := Joined F m (fun j => j ∈ js)
noncomputable abbrev parts (F : Frame) (m : Place) (js : List Nat) :=
  blocks F m (fun j => j ∈ js)

theorem initial_parts (F : Frame) (m : Place) : parts F m [] = classes F := by
  have eq : Along F m [] = Connected F := by
    funext x y
    exact propext ⟨fun h => h.empty (fun _ => List.not_mem_nil),fun h => .cycle h⟩
  unfold parts blocks classes
  rw [show Joined F m (fun j => j ∈ ([] : List Nat)) = Connected F from eq]

/-- Inserting a single pair only affects its incident blocks. The new
partition identifies exactly those two old blocks. -/
theorem one_pair (js : List Nat) (ends : ∀ b, m e b ∈ F.points) :
    let old := parts F m js
    let new := parts F m (e::js)
    if Along F m js (m e false) (m e true) then old.length = new.length
    else old.length = new.length + 1 := by
  let P := Along F m js
  let Q := Along F m (e::js)
  have promote {a b} (p : P a b) : Q a b :=
    p.map (fun j h => .pair (List.mem_cons_of_mem _ h))
  have join : Q (m e false) (m e true) := .pair List.mem_cons_self
  dsimp only
  split
  · rename_i same
    have eq : Q = P := by
      funext x y
      exact propext ⟨fun path => path.map (fun j h => by
        rcases List.mem_cons.mp h with rfl|h
        · exact same
        exact .pair h),promote⟩
    unfold parts blocks
    exact congrArg (fun f => (F.points.map f).eraseDups.length) eq.symm
  · rename_i apart
    let old := parts F m js
    let new := parts F m (e::js)
    let rest := old.erase (P (m e true))
    have member (b) : P (m e b) ∈ old := block_mem.mpr ⟨_,ends b,rfl⟩
    have nd : old.Nodup := distinct _ _ _
    have rmem {p} : p ∈ rest ↔ p ∈ old ∧ p ≠ P (m e true) := by
      constructor
      · intro hp
        exact ⟨List.mem_of_mem_erase hp,fun e => nd.not_mem_erase (e ▸ hp)⟩
      exact fun h => (List.mem_erase_of_ne h.2).mpr h.1
    let R (p q : Point → Prop) := ∃ x ∈ F.points, P x = p ∧ Q x = q
    have lower : rest.length ≤ new.length := by
      apply compare R (nd.erase _)
      · intro p hp
        obtain ⟨x,hx,rfl⟩ := block_mem.mp (rmem.mp hp).1
        exact ⟨_,block_mem.mpr ⟨x,hx,rfl⟩,x,hx,rfl,rfl⟩
      · rintro p hp p' hp' q ⟨x,_,rfl,rfl⟩ ⟨y,_,rfl,eq⟩
        have path : Q y x := same_block.mp eq
        rcases path.split (B := fun i => i ∈ js) (e := e) (fun j => List.mem_cons.mp)
          with h|⟨b,h,k⟩
        · exact same_block.mpr h.symm
        cases b
        · exact False.elim ((rmem.mp hp).2 (same_block.mpr k.symm))
        · exact False.elim ((rmem.mp hp').2 (same_block.mpr h))
    have upper : new.length ≤ rest.length := by
      apply compare (fun q p => R p q) (distinct _ _ _)
      · intro q hq
        obtain ⟨x,hx,rfl⟩ := block_mem.mp hq
        by_cases eq : P x = P (m e true)
        · have ne : P (m e false) ≠ P (m e true) := fun h => apart (same_block.mp h)
          exact ⟨_,rmem.mpr ⟨member false,ne⟩,_,ends false,rfl,
            same_block.mpr (join.trans (promote (same_block.mp eq)).symm)⟩
        exact ⟨_,rmem.mpr ⟨block_mem.mpr ⟨_,hx,rfl⟩,eq⟩,x,hx,rfl,rfl⟩
      · rintro q _ q' _ p ⟨x,_,rfl,rfl⟩ ⟨y,_,eq,rfl⟩
        exact same_block.mpr (promote (same_block.mp eq)).symm
    have len : rest.length = old.length - 1 := List.length_erase_of_mem (member true)
    have := List.length_pos_of_mem (member true)
    change old.length = new.length + 1
    omega

/-- Start with r cycles and insert the pairs in the order from the
tail of the list to its head. -/
theorem count (js : List Nat) (ends : ∀ i ∈ js, ∀ b, m i b ∈ F.points) :
    (classes F).length ≤ (parts F m js).length + js.length := by
  induction js with
  | nil => simp only [initial_parts,List.length_nil,Nat.add_zero,Nat.le_refl]
  | cons e js ih =>
    have prev := ih (fun i h => ends _ (List.mem_cons_of_mem _ h))
    have step := one_pair js (ends e List.mem_cons_self)
    dsimp only at step
    rw [List.length_cons]
    split at step <;> omega

inductive Merges (F : Frame) (m : Place) : List Nat → Prop
  | nil : Merges F m []
  | cons {e js} : Merges F m js → ¬Along F m js (m e false) (m e true) →
      (parts F m js).length = (parts F m (e::js)).length + 1 → Merges F m (e::js)

/-- Equality forces a merger at every step in the chosen order. -/
theorem every_merge (js : List Nat) (ends : ∀ i ∈ js, ∀ b, m i b ∈ F.points)
    (tight : (classes F).length = (parts F m js).length + js.length) :
    Merges F m js := by
  induction js with
  | nil => exact .nil
  | cons e js ih =>
    have tail := fun i (h : i ∈ js) => ends i (List.mem_cons_of_mem _ h)
    have bound := count js tail
    have step := one_pair js (ends e List.mem_cons_self)
    dsimp only at step
    rw [List.length_cons] at tight
    split at step
    · omega
    · exact .cons (ih tail (by omega)) (by assumption) step

/-- Put the prescribed edge last. Since it merges two blocks, its
ends lie on opposite sides after opening that edge. -/
theorem bridge {js : List Nat}
    (ends : ∀ i ∈ js, ∀ b, m i b ∈ F.points)
    (hid : ∀ i, i ∈ js ↔ A i)
    (eq : (classes F).length = js.length+1)
    (cov : ∀ x ∈ F.points, Joined F m A x F.root) (h : A e) :
    ¬ Joined F m (fun i => A i ∧ i ≠ e) (m e false) (m e true) := by
  let order := e :: js.erase e
  have perm : js.Perm order := List.perm_cons_erase ((hid e).mpr h)
  have pins := fun i (hi : i ∈ order) => ends _ (perm.mem_iff.mpr hi)
  have one : (parts F m order).length = 1 := by
    have up : parts F m order ⊆ [Along F m order F.root] := by
      intro c hc
      obtain ⟨x,hx,rfl⟩ := block_mem.mp hc
      exact List.mem_singleton.mpr (same_block.mpr ((cov x hx).map
        (fun i a => .pair (perm.mem_iff.mp ((hid i).mpr a)))))
    have le : (parts F m order).length ≤ 1 := (distinct _ _ _).length_le_of_subset up
    have pos := List.length_pos_of_mem (show Along F m order (m e false) ∈ parts F m order
      from block_mem.mpr ⟨_,ends e ((hid e).mpr h) false,rfl⟩)
    omega
  have merges := every_merge order pins (by rw [one,eq,perm.length_eq,Nat.add_comm])
  change Merges F m (e :: js.erase e) at merges
  cases merges with
  | cons _ apart _ =>
    exact fun path => apart (path.map (fun j a =>
      .pair ((List.mem_erase_of_ne a.2).mpr ((hid j).mpr a.1))))

/-- Choose an edge along a path between distinct cycles. A bridge
used by that path separates its endpoints in the entire tree. -/
theorem separate (br : ∀ e, A e →
    ¬ Joined F m (fun i => A i ∧ i ≠ e) (m e false) (m e true))
    (apart : ¬Connected F x y) (js : List Nat) (nd : js.Nodup)
    (sub : ∀ i ∈ js, A i) (path : Joined F m (fun i => i ∈ js) x y) :
    ∃ e, A e ∧ ¬Joined F m (fun i => A i ∧ i ≠ e) x y := by
  induction js with
  | nil => exact False.elim (apart (path.empty (fun _ => List.not_mem_nil)))
  | cons i js ih =>
    obtain ⟨out,rest⟩ := List.nodup_cons.mp nd
    have dec : ∀ j, j ∈ i::js → j=i ∨ j ∈ js := fun _ => List.mem_cons.mp
    have below : ∀ j ∈ js, A j := fun _ h => sub _ (List.mem_cons_of_mem _ h)
    rcases path.split dec with p|⟨b,s,t⟩
    · exact ih rest below p
    have hi := sub i List.mem_cons_self
    refine ⟨i,hi,fun alt => br i hi ?_⟩
    have push (j) (h : j ∈ js) :
        Joined F m (fun k => A k ∧ k ≠ i) (m j false) (m j true) :=
      .pair ⟨below j h,fun a => out (a ▸ h)⟩
    have edge := (s.map push).symm.trans (alt.trans (t.map push).symm)
    cases b
    · exact edge
    · exact edge.symm

end Deletion
end Qwe.Rauzy.Seven
