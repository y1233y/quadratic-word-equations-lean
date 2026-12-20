import Qwe.HardCover

/-! # Occurrences in the generated equation
All variables are on the pattern side. Each occurs at most once among
all choice tests and at most once among all vertex tests. -/
namespace Qwe.Hard
open Sym

variable {x y i j n : Nat} {ts : List Triple}

private theorem incident_bound (x i j : Nat) (t : Triple) :
    occ j (incident x i t) ≤ 1 ∧
    (0 < occ j (incident x i t) → 5*i ≤ j ∧ j < 5*i+3) := by
  unfold incident
  repeat' first | split | (simp only [occ,var.injEq,Nat.add_zero]; try split) | omega

private theorem incident_unique (t : Triple) (a : 0 < occ j (incident x i t))
    (b : 0 < occ j (incident y i t)) : x = y := by
  grind [incident,occ]

theorem column_bound (x i j : Nat) (ts : List Triple) :
    occ j (column x i ts) ≤ 1 ∧
    (0 < occ j (column x i ts) → 5*i ≤ j ∧ j < 5*(i+ts.length)) := by
  induction ts generalizing i with
  | nil => simp [column,occ]
  | cons t ts ih =>
    have := incident_bound x i j t
    specialize ih (i+1)
    rw [column,occ_append,List.length_cons]
    omega

private theorem column_unique (a : 0 < occ j (column x i ts))
    (b : 0 < occ j (column y i ts)) : x = y := by
  induction ts generalizing i with
  | nil => simp [column,occ] at a
  | cons t ts ih =>
    have u := incident_bound x i j t
    have v := incident_bound y i j t
    have g := column_bound x (i+1) j ts
    have h := column_bound y (i+1) j ts
    rw [column,occ_append] at a b
    by_cases lt : j < 5*i+3
    · exact incident_unique (i := i) (j := j) t (by omega) (by omega)
    · exact ih (i := i+1) (by omega) (by omega)

private theorem occ_some (j : Nat) (w : Nat → Word) (xs : List Nat)
    (positive : 0 < occ j (xs.flatMap w)) : ∃ i ∈ xs, 0 < occ j (w i) := by
  induction xs with
  | nil => simp [occ] at positive
  | cons x xs ih =>
    rw [List.flatMap_cons,occ_append] at positive
    by_cases h : 0 < occ j (w x)
    · exact ⟨x,List.mem_cons_self,h⟩
    obtain ⟨i,m,s⟩ := ih (by omega)
    exact ⟨i,List.mem_cons_of_mem _ m,s⟩

private theorem occ_family (j n : Nat) (w : Nat → Word) (once : ∀ x, occ j (w x) ≤ 1)
    (unique : ∀ x y, 0 < occ j (w x) → 0 < occ j (w y) → x = y) :
    occ j ((List.range n).flatMap w) ≤ 1 := by
  induction n with
  | zero => simp [occ]
  | succ n ih =>
    rw [List.range_succ,List.flatMap_append,List.flatMap_singleton,occ_append]
    have lim := once n
    by_cases a : 0 < occ j ((List.range n).flatMap w)
    · obtain ⟨x,m,h⟩ := occ_some _ _ _ a
      have no : ¬0 < occ j (w n) := fun k => (Nat.ne_of_lt (List.mem_range.mp m)) (unique x n h k)
      omega
    omega

theorem quadratic (n : Nat) (ts : List Triple) : Quadratic (equation n ts) := by
  intro j
  rw [equation,occ_pack,tests,List.flatMap_append,List.flatMap_map,List.flatMap_map,occ_append]
  refine Nat.add_le_add (b := 1) (d := 1) ?_ ?_
  · apply occ_family _ _ _ (fun x => (pick_occ j x).1)
    intro x y a b
    have := (pick_occ j x).2 a
    have := (pick_occ j y).2 b
    omega
  · exact occ_family _ _ _ (fun x => (column_bound x 0 j ts).1)
      (fun x y a b => column_unique (j := j) (i := 0) (ts := ts) a b)

private theorem column_plain (x i : Nat) (ts : List Triple) (c : Nat) :
    con c ∉ column x i ts := by
  induction ts generalizing i with
  | nil => simp [column]
  | cons t ts ih =>
    simp only [column,List.mem_append,not_or]
    exact ⟨by unfold incident; repeat' first | split | simp, ih _⟩

theorem alphabet (n : Nat) (ts : List Triple) : AlphabetOn [0,1] (equation n ts) := by
  apply pack_alphabet
  simp only [tests,List.mem_append,List.mem_map]
  rintro _ (⟨i,_,rfl⟩|⟨x,_,rfl⟩)
  · exact pick_binary _
  · exact ⟨fun c h => False.elim (column_plain x 0 ts c h),by simp [checkVertex]⟩

theorem binary_iff (valid : Bounded n ts) :
    ExactCover n ts ↔ Quadratic (equation n ts) ∧ SatOver [0,1] (equation n ts) := by
  rw [satOver_iff_sat (alphabet _ _),sat_iff valid,and_iff_right (quadratic _ _)]

theorem ground (n : Nat) (ts : List Triple) (j : Nat) :
    occ j (equation n ts).2 = 0 := no_var_text _ _

theorem names_bounded (n : Nat) (ts : List Triple) (j : Nat)
    (seen : 0 < occ j (equation n ts).1) : j < 5*ts.length := by
  have all : 0 < occ j (pack (tests n ts)).1 + occ j (pack (tests n ts)).2 :=
    Nat.lt_of_lt_of_le seen (Nat.le_add_right ..)
  rw [occ_pack,tests,List.flatMap_append,List.flatMap_map,List.flatMap_map,occ_append] at all
  by_cases hit : 0 < occ j ((List.range ts.length).flatMap (fun a => (pick a).pat))
  · obtain ⟨i,m,u⟩ := occ_some _ _ _ hit
    have a := List.mem_range.mp m
    have b := (pick_occ j i).2 u
    omega
  have other : 0 < occ j ((List.range n).flatMap (fun a => (checkVertex ts a).pat)) := by omega
  obtain ⟨i,_,u⟩ := occ_some _ _ _ other
  simpa using ((column_bound i 0 j ts).2 u).2

end Qwe.Hard
