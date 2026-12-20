import Qwe.NearClique

/-! Recover the literal consecutive name groups in §14.2 from the
comparison inequalities, preserving the original names in both lists. -/
namespace Qwe.Rauzy.Near
open Select Promote

namespace Sections
variable {l u : List Nat} {r : Nat → Nat} {x y n : Nat}

def block (r : Nat → Nat) (l : List Nat) (k : Nat) := l.filter fun i => decide (r i = k)

@[simp] theorem mem_block : x ∈ block r l n ↔ x ∈ l ∧ r x = n := by simp [block]

private theorem partition (k : Nat) (h : l.Pairwise (fun x y => r x ≤ r y)) :
    (l.filter fun i => decide (k ≤ r i)) =
    block r l k ++ (l.filter fun i => decide (k+1 ≤ r i)) := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    obtain ⟨lt,sorted⟩ := List.pairwise_cons.mp h
    specialize ih sorted
    rcases Nat.lt_trichotomy (r x) k with e | e | e
    · have a : ¬k ≤ r x := by omega
      have b : ¬k+1 ≤ r x := by omega
      simpa [block,a,b,Nat.ne_of_lt e] using ih
    · simpa [block,e] using ih
    · have no : block r l k = [] := by
        apply List.filter_eq_nil_iff.mpr
        intro j hj m
        have := lt j hj
        have := of_decide_eq_true m
        omega
      rw [no,List.nil_append] at ih
      simp only [block,List.filter_cons]
      rw [ih,show (l.filter fun i => decide (r i = k)) = [] from no]
      simp [Nat.le_of_lt e,Nat.ne_of_gt e,show k+1 ≤ r x by omega]

theorem partition8 (h : l.Pairwise (fun x y => r x ≤ r y)) (small : ∀ x ∈ l, r x ≤ 7) :
    l = block r l 0 ++ block r l 1 ++ block r l 2 ++ block r l 3 ++
      block r l 4 ++ block r l 5 ++ block r l 6 ++ block r l 7 := by
  have large : (l.filter fun i => decide (8 ≤ r i)) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro j hj m
    exact Nat.not_le_of_lt (Nat.lt_succ_of_le (small j hj)) (of_decide_eq_true m)
  have eq := partition 0 h
  rw [partition 1 h,partition 2 h,partition 3 h,partition 4 h,partition 5 h,partition 6 h,
      partition 7 h,large] at eq
  simpa [List.append_assoc,List.filter_eq_self.mpr (show ∀ i ∈ l, true = true by simp)] using eq

theorem sorted (d : l.Nodup) : l.Pairwise (fun x y => l.idxOf x < l.idxOf y) := by
  rw [List.pairwise_iff_getElem]
  intro i j hi hj ij
  rwa [d.idxOf_getElem,d.idxOf_getElem]

theorem monotone (d : l.Nodup) (lt : ∀ x ∈ l, ∀ y ∈ l, l.idxOf x < l.idxOf y → r x ≤ r y) :
    l.Pairwise (fun x y => r x ≤ r y) := by
  rw [List.pairwise_iff_getElem]
  intro i j hi hj ij
  apply lt _ (List.getElem_mem hi) _ (List.getElem_mem hj)
  rwa [d.idxOf_getElem,d.idxOf_getElem]

theorem one (d : l.Nodup) (ex : x ∈ l) (a : r x = n) (h : ∀ y ∈ l, r y = n → y = x) :
    block r l n = [x] := by
  apply List.Perm.eq_of_pairwise (le := fun i j => l.idxOf i < l.idxOf j)
    (fun _ _ _ _ l r => by omega) ((sorted d).filter _) (by simp)
  apply (List.perm_ext_iff_of_nodup (d.filter _) (by simp)).mpr
  intro y
  rw [List.mem_filter,decide_eq_true_eq,List.mem_singleton]
  exact ⟨fun p => h y p.1 p.2,fun e => e.symm ▸ ⟨ex,a⟩⟩

theorem reverse {a b : List Nat} (du : l.Nodup) (dv : u.Nodup)
    (ha : a.Sublist l) (hb : b.Sublist u) (same : ∀ x, x ∈ a ↔ x ∈ b)
    (rev : ∀ x ∈ a, ∀ y ∈ a, l.idxOf x < l.idxOf y → u.idxOf y < u.idxOf x) :
    b = a.reverse := by
  have perm := (List.perm_ext_iff_of_nodup (du.sublist ha) (dv.sublist hb)).mpr same
  symm
  refine ((List.reverse_perm a).trans perm).eq_of_pairwise
    (le := fun x y => u.idxOf x < u.idxOf y) (fun _ _ _ _ h g => by omega)
    ?_ ((sorted dv).sublist hb)
  rw [List.pairwise_reverse,List.pairwise_iff_getElem]
  intro i j hi hj ij
  exact rev _ (List.getElem_mem hi) _ (List.getElem_mem hj)
    (List.pairwise_iff_getElem.mp ((sorted du).sublist ha) i j hi hj ij)

end Sections
end Qwe.Rauzy.Near
