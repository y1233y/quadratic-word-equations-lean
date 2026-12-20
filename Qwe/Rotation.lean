import Qwe.Quadratic

/-!
# Shortening one run by deleting rotations (§3.2)

A left run consists of size-preserving extensions of the same leading
variable. If its other occurrence is on the opposite side, each move
rotates the prefix before this occurrence. If not, each move consumes
one symbol on the opposite side. Swapping sides treats right runs.
-/

namespace Qwe

theorem Path.flip {e f : Eqn} {n : Nat} (p : Path n e f) : Path n e.swap f.swap := by
  induction p with
  | nil => exact .nil _
  | cons s _ ih => exact .cons s.flip ih

inductive LeftRun (x : Nat) : Nat → Eqn → Eqn → Prop where
  | nil (e : Eqn) : LeftRun x 0 e e
  | cons {u v : Word} {y : Sym} {k : Nat} {f : Eqn}
      (hne : y ≠ .var x)
      (same : size (.var x :: ext x y u, ext x y v) = size (.var x :: u, y :: v))
      (tail : LeftRun x k (.var x :: ext x y u, ext x y v) f) :
      LeftRun x (k + 1) (.var x :: u, y :: v) f

abbrev RightRun (x k : Nat) (e f : Eqn) := LeftRun x k e.swap f.swap

namespace LeftRun

variable {x k : Nat} {e f : Eqn} {u v a b c : Word}

theorem path (r : LeftRun x k e f) : Path k e f := by
  induction r with
  | nil => exact .nil _
  | cons h _ _ ih => exact .cons (.extendL h) ih

theorem preserve (r : LeftRun x k e f) : size f = size e := by
  induction r with
  | nil => rfl
  | cons _ hs _ ih => exact ih.trans hs

theorem trans {l : Nat} {g : Eqn} (r : LeftRun x k e f) (s : LeftRun x l f g) :
    LeftRun x (k+l) e g := by
  induction r with
  | nil => simpa using s
  | cons hn hs _ ih => rw [Nat.succ_add]; exact .cons hn hs (ih s)

private theorem ext_id {y : Sym} (hu : occ x u = 0) : ext x y u = u := by
  induction u with
  | nil => rfl
  | cons a u ih =>
    rw [occ] at hu
    by_cases ha : a = .var x
    · simp [ha] at hu
    · rw [ite_eq_right ha] at hu
      change (if a = .var x then [y, .var x] else [a]) ++ ext x y u = _
      rw [ite_eq_right ha, ih (by omega)]
      rfl

private theorem split_one (hv : occ x v = 1) :
    ∃ a b : Word, v = a ++ (.var x :: b) ∧ occ x a = 0 ∧ occ x b = 0 := by
  induction v with
  | nil => cases hv
  | cons y v ih =>
    rw [occ] at hv
    by_cases hy : y = .var x
    · rw [ite_eq_left hy] at hv
      exact ⟨[], v, by rw [hy]; rfl, rfl, by omega⟩
    · rw [ite_eq_right hy] at hv
      obtain ⟨a, b, hv, ha, hb⟩ := ih (by omega)
      exact ⟨y :: a, b, by rw [hv]; rfl, by simp [occ, hy, ha], hb⟩

private theorem ext_once {y : Sym} (ha : occ x a = 0) (hb : occ x b = 0) :
    ext x y (a ++ (.var x :: b)) = a ++ (y :: .var x :: b) := by
  have happ : ext x y (a ++ (.var x :: b)) =
      ext x y a ++ ext x y (.var x :: b) := by simp [ext, subst]
  rw [happ, ext_id ha]
  change a ++ ((if Sym.var x = .var x then [y, .var x] else [.var x]) ++ ext x y b) = _
  rw [ite_eq_left rfl, ext_id hb]
  rfl

private theorem consume (r : LeftRun x k e f) (h : occ x e.2 = 0) :
    k ≤ e.2.length := by
  induction r with
  | nil => exact Nat.zero_le _
  | @cons u v y k f ne _ _ ih =>
    change occ x (y :: v) = 0 at h
    rw [occ, ite_eq_right ne] at h
    have hv : occ x v = 0 := by omega
    change occ x (ext x y v) = 0 → k ≤ (ext x y v).length at ih
    rw [ext_id hv] at ih
    exact Nat.succ_le_succ (ih hv)

/-- Delete the prescribed initial moves of a run. In the resulting
source, the consumed prefix occurs just before the other copy of x. -/
private theorem strip (ha : occ x a = 0) (hc : occ x c = 0)
    (hu : occ x u = 0) (hb : occ x b = 0)
    (r : LeftRun x k (.var x :: u, (a ++ c) ++ (.var x :: b)) f)
    (hk : a.length ≤ k) :
    LeftRun x (k - a.length) (.var x :: u, (c ++ a) ++ (.var x :: b)) f := by
  induction a generalizing c k with
  | nil => simpa using r
  | cons y a ih =>
    rw [List.length_cons] at hk
    cases k with
    | zero => omega
    | succ k =>
      change LeftRun x (k+1) (.var x :: u, y :: ((a ++ c) ++ (.var x :: b))) f at r
      cases r with
      | cons ne _ tail =>
        rw [occ, ite_eq_right ne] at ha
        have ha' : occ x a = 0 := by omega
        have hs : occ x (a ++ c) = 0 := by simp [ha', hc]
        rw [ext_id hu, ext_once hs hb] at tail
        have hc' : occ x (c ++ [y]) = 0 := by simp [occ, hc, ne]
        have ht : LeftRun x k (.var x :: u, (a ++ (c ++ [y])) ++ (.var x :: b)) f := by
          simpa only [List.append_assoc, List.singleton_append] using tail
        have hrot := ih ha' hc' ht (by omega)
        simpa only [List.append_assoc, List.singleton_append, List.length_cons,
          Nat.succ_sub_succ_eq_sub] using hrot

/-- A long run on the opposite occurrence can be replaced by a
run strictly shorter than the length of the rotating prefix. -/
private theorem rotations (ha : occ x a = 0) (hu : occ x u = 0)
    (hb : occ x b = 0) (hpos : 0 < a.length)
    (r : LeftRun x k (.var x :: u, a ++ (.var x :: b)) f) :
    ∃ j < a.length, LeftRun x j (.var x :: u, a ++ (.var x :: b)) f := by
  induction k using Nat.strongRecOn with
  | ind k ih =>
    by_cases hk : k < a.length
    · exact ⟨k, hk, r⟩
    · have h := strip (c := []) ha rfl hu hb (by simpa using r)
                  (show a.length ≤ k by omega)
      exact ih _ (show k - a.length < k by omega) (by simpa using h)

/-- Every left run may be shortened to at most the initial size.
Size preservation already forces the winning variable to occur twice. -/
theorem shorten (r : LeftRun x k e f) : ∃ j ≤ size e, LeftRun x j e f := by
  by_cases h : occ x e.2 = 0
  · exact ⟨k, Nat.le_trans (consume r h) (Nat.le_add_left _ _), r⟩
  cases r with
  | nil => exact ⟨0, Nat.zero_le _, .nil _⟩
  | @cons u v y k f ne same tail =>
    have r := LeftRun.cons ne same tail
    change occ x (y :: v) ≠ 0 at h
    rw [occ, ite_eq_right ne] at h
    have count := same
    simp only [size, ext_len, List.length_cons] at count
    obtain ⟨a, b, eq, ha, hb⟩ := split_one (show occ x v = 1 by omega)
    have hy : occ x (y :: a) = 0 := by simp [occ, ne, ha]
    rw [eq] at r ⊢
    have hrun : LeftRun x (k+1) (.var x :: u, (y :: a) ++ (.var x :: b)) f := r
    obtain ⟨j, hj, hjrun⟩ :=
      rotations hy (show occ x u = 0 by omega) hb (by simp) hrun
    refine ⟨j, ?_, hjrun⟩
    simp only [size, List.length_cons, List.length_append] at hj ⊢
    omega

theorem short_path (r : LeftRun x k e f) : ∃ j ≤ size e, Path j e f := by
  obtain ⟨j,hj,t⟩ := r.shorten
  exact ⟨j, hj, t.path⟩

end LeftRun

namespace RightRun

variable {x k : Nat} {e f : Eqn}

theorem path (r : RightRun x k e f) : Path k e f := (LeftRun.path r).flip

theorem shorten (r : RightRun x k e f) : ∃ j ≤ size e, RightRun x j e f := by
  obtain ⟨j,hj,t⟩ := LeftRun.shorten r
  exact ⟨j, by simpa [size, Nat.add_comm] using hj, t⟩

theorem short_path (r : RightRun x k e f) : ∃ j ≤ size e, Path j e f := by
  obtain ⟨j,hj,t⟩ := shorten r
  exact ⟨j,hj,path t⟩

end RightRun
end Qwe
