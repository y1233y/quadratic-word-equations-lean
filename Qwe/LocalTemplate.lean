import Qwe.Local

/-!
# Separated-pair templates in §11

A template keeps the five letters of EdCbA and one representative of
each selected cell among numbers 0 to 9 of Finite check 33. The cell
number 10 is absent in the template considered by the paper. The
count here applies to the finite templates. The general argument for
coalescing repeated entries in a cell is separate from this check.
-/
namespace Qwe.Local.Template

def build (selected : List Nat) : Row :=
  let slots := fun (upper : Bool) (order : List Nat) =>
    order.filterMap fun j => do
      let c ← cells[j]?
      if selected.contains j then
        let x := Int.ofNat (6+j)
        if upper then some (c.up, x) else some (c.lo, signedName c x)
      else none
  normalize (atSlots (top 5) (slots true upperOrder))
    (atSlots separated (slots false lowerOrder))

/-- Labels are indexed by the gaps 1,...,n. Index 0 is unused. -/
def color (labels : List Nat) (i : Nat) := labels[i-1]?.getD 0

/-- Starting with distinct labels, identify labels across each edge.
    Only a lower bound on the number of components is needed. -/
def colorCandidate (p : Row) : List Nat :=
  (contractedEdges p).foldl (fun labels e =>
    let a := color labels e.1
    let b := color labels e.2
    if a == b then labels else labels.map (fun x => if x == b then a else x))
    (indices p.length)

/-- Undirected reachability on the graph obtained by contracting T. -/
inductive Connected (p : Row) : Nat → Nat → Prop where
  | refl (i : Nat) : Connected p i i
  | edge {i j : Nat} : (i,j) ∈ contractedEdges p → Connected p i j
  | symm {i j : Nat} : Connected p i j → Connected p j i
  | trans {i j k : Nat} : Connected p i j → Connected p j k → Connected p i k

/-- A list of at least n-5 pairwise disconnected vertices implies a
    lower bound of n-5 on the number of components after contraction. -/
def MuLEFive (p : Row) : Prop :=
  ∃ vs : List Nat, p.length ≤ vs.length + 5 ∧
    (∀ i ∈ vs, 1 ≤ i ∧ i ≤ p.length) ∧
    vs.Pairwise (fun i j => ¬Connected p i j)

def representatives (n : Nat) (labels : List Nat) :=
  (indices n).filter fun i => color labels i == i

def cert (p : Row) : Bool :=
  let labels := colorCandidate p
  p.length ≤ (representatives p.length labels).length + 5 &&
    (contractedEdges p).all (fun e => color labels e.1 == color labels e.2)

theorem sameColor {p : Row} {labels : List Nat}
    (h : ∀ e ∈ contractedEdges p, color labels e.1 = color labels e.2)
    {i j : Nat} (c : Connected p i j) : color labels i = color labels j := by
  induction c with
  | refl => rfl
  | edge e => exact h _ e
  | symm _ ih => exact ih.symm
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

theorem cert_sound {p : Row} (h : cert p = true) : MuLEFive p := by
  simp only [cert, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.all_eq_true] at h
  let c := colorCandidate p
  refine ⟨representatives p.length c, h.1, ?_, ?_⟩
  · intro i hi
    obtain ⟨j,hj,he⟩ := List.mem_map.mp (List.mem_filter.mp hi).1
    have := List.mem_range.mp hj
    omega
  · have hd : (indices p.length).Pairwise (· ≠ ·) := by
      unfold indices
      rw [List.pairwise_map]
      exact List.Pairwise.imp (fun h e => h (Nat.succ.inj e)) List.nodup_range
    have pd : (representatives p.length c).Pairwise (· ≠ ·) :=
      hd.filter _
    apply pd.imp_of_mem
    intro i j hi hj hij hc
    have h1 : color c i = i := beq_iff_eq.mp (List.mem_filter.mp hi).2
    have h2 : color c j = j := beq_iff_eq.mp (List.mem_filter.mp hj).2
    exact hij (h1.symm.trans ((sameColor h.2 hc).trans h2))

def choices : List Nat → List (List Nat)
  | [] => [[]]
  | i :: is =>
    let rest := choices is
    rest ++ rest.map (fun ys => i :: ys)

theorem includes (f : Nat → Bool) (is : List Nat) : is.filter f ∈ choices is := by
  induction is with
  | nil => simp [choices]
  | cons i is ih =>
    rw [choices, List.filter_cons]
    split
    · exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨is.filter f, ih, rfl⟩))
    · exact List.mem_append.mpr (Or.inl ih)

def cases := choices (List.range 10)
theorem count : cases.length = 1024 := by decide +kernel

/-- NBkjiFGHedcoMAl and the ten labels in §11. -/
theorem full :
    build (List.range 10) = [14,2,-11,-10,-9,6,7,8,-5,-4,-3,-15,13,1,-12] ∧
    (colorCandidate (build (List.range 10))).eraseDups.length = 10 := by decide +kernel

set_option maxRecDepth 8192
set_option maxHeartbeats 32000000

def good (xs : List Nat) : Bool := cert (build xs)

/- Each block covers all choices of the final six bits. The equality
   in checked verifies the partition including its order. -/
private def block (initial : List Nat) :=
  (choices [4, 5, 6, 7, 8, 9]).map (initial ++ ·)

set_option Elab.async false

private theorem test0 : (block []).all good = true := by decide +kernel
private theorem test1 : (block [3]).all good = true := by decide +kernel
private theorem test2 : (block [2]).all good = true := by decide +kernel
private theorem test3 : (block [2, 3]).all good = true := by decide +kernel
private theorem test4 : (block [1]).all good = true := by decide +kernel
private theorem test5 : (block [1, 3]).all good = true := by decide +kernel
private theorem test6 : (block [1, 2]).all good = true := by decide +kernel
private theorem test7 : (block [1, 2, 3]).all good = true := by decide +kernel
private theorem test8 : (block [0]).all good = true := by decide +kernel
private theorem test9 : (block [0, 3]).all good = true := by decide +kernel
private theorem test10 : (block [0, 2]).all good = true := by decide +kernel
private theorem test11 : (block [0, 2, 3]).all good = true := by decide +kernel
private theorem test12 : (block [0, 1]).all good = true := by decide +kernel
private theorem test13 : (block [0, 1, 3]).all good = true := by decide +kernel
private theorem test14 : (block [0, 1, 2]).all good = true := by decide +kernel
private theorem test15 : (block [0, 1, 2, 3]).all good = true := by decide +kernel

private theorem partition (xs ys : List Nat) :
    choices (xs ++ ys) = (choices xs).flatMap
      (fun zs => (choices ys).map (zs ++ ·)) := by
  induction xs with
  | nil => simp [choices]
  | cons a xs ih =>
    rw [List.cons_append, choices, ih, choices, List.flatMap_append]
    simp only [List.map_flatMap, List.map_map, List.flatMap_map, Function.comp_def,
      List.cons_append]

theorem checked :
    cases.all good = true := by
  have h : cases = (choices [0,1,2,3]).flatMap block :=
    partition [0,1,2,3] [4,5,6,7,8,9]
  rw [h, List.all_flatMap]
  simp only [choices, List.map_cons, List.map_nil, List.nil_append, List.cons_append,
    List.all_cons, List.all_nil, Bool.true_and,
    test0, test1, test2, test3, test4, test5, test6, test7,
    test8, test9, test10, test11, test12, test13, test14, test15]

theorem allSelections (f : Nat → Bool) :
    MuLEFive (build ((List.range 10).filter f)) :=
  cert_sound (List.all_eq_true.mp checked _ (includes f (List.range 10)))

end Qwe.Local.Template
