import Qwe.SelectOrder
import Qwe.SelectValuesBasic

/-! Condition A assigns values to reference variables. The selection argument
works with the corresponding two occurrence values. Bounds need only be imposed
on names present in the pair, since all unused names can be assigned zero. -/
namespace Qwe.Rauzy.Select

open Negative (score SortedOne)

variable {s t : State} {l : List Nat} {a b : Nat → Int} {i j : Nat}

private theorem first (h : SortedOne (l.map a)) : a (l.headD 0) = 1 := by
  have hh := h.1
  cases l with
  | nil => contradiction
  | cons i l => exact Option.some.inj hh

private theorem ordered (h : SortedOne (l.map a)) (hi : i ∈ l) (hj : j ∈ l)
    (lt : l.idxOf i < l.idxOf j) : a i ≥ a j := by
  have b := List.pairwise_iff_getElem.mp (List.pairwise_map.mp h.2) _ _
    (List.idxOf_lt_length_iff.mpr hi) (List.idxOf_lt_length_iff.mpr hj) lt
  simpa only [List.getElem_idxOf] using b

private theorem as_sorted (nd : l.Nodup) (nonempty : l ≠ []) (start : a (l.headD 0) = 1)
    (decr : ∀ i ∈ l, ∀ j ∈ l, l.idxOf i < l.idxOf j → a i ≥ a j) :
    SortedOne (l.map a) := by
  constructor
  · cases l with
    | nil => contradiction
    | cons i l => exact congrArg some start
  · apply List.pairwise_map.mpr
    apply List.pairwise_iff_getElem.mpr
    intro i j hi hj lt
    exact decr _ (List.getElem_mem hi) _ (List.getElem_mem hj)
      (by rw [nd.idxOf_getElem _ hi,nd.idxOf_getElem _ hj]; exact lt)

theorem condition (v : Proper s) (h : Values s (names s.1) a b) : conditionA s := by
  let f (i : Nat) := if i ∈ names s.1 then score a (signAt s.1) i else 0
  have incl (i : Nat) (hi : i ∈ names s.1) : i ∈ kept s (names s.1) :=
    List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hi)
  obtain ⟨x,y,u,w,top,bot,_⟩ := v.2.1
  change names s.1 = x::u at top
  change names s.2 = y::w at bot
  have bound : Negative.Bounded f := by
    intro i
    by_cases hi : i ∈ names s.1
    · have range := h.up i (incl i hi)
      simp only [f,ite_eq_left hi,score]
      split <;> omega
    · simp [f,hi]
  have left : Negative.values f (forget s).1 = (names s.1).map a := by
    apply List.map_congr_left
    intro i hi
    change i ∈ names s.1 at hi
    change score f (signAt s.1) i = a i
    cases e : signAt s.1 i <;> simp [score,f,e,hi]
  have right : Negative.values f (forget s).2 = (names s.2).map b := by
    apply List.map_congr_left
    intro i hi
    have mem := v.1.2.mem_iff.mpr hi
    have rel := h.rel i (incl i mem)
    change score f (signAt s.2) i = b i
    cases e : signAt s.1 i <;> cases d : signAt s.2 i <;>
      simp [Neg,Negative.negative,forget,strip,e,d] at rel <;> simp [score,f,mem,e,d,rel]
  refine ⟨f,bound,?_⟩
  rw [Negative.Witness,left,right]
  exact ⟨as_sorted v.1.1 (by rw [top]; simp) h.top
    (fun i hi j hj => h.u i (incl i hi) j (incl j hj)),
    as_sorted (v.1.2.nodup v.1.1) (by rw [bot]; simp) h.bot
    (fun i hi j hj => h.v i (incl i (v.1.2.mem_iff.mpr hi)) j (incl j (v.1.2.mem_iff.mpr hj)))⟩


/-- Transport a witness to the original coordinates. Only the two heads,
relative order and agreement of occurrence signs are used. -/
theorem project_values (vt : Valid t) (h : conditionA t)
    (tx : X t = X s) (ty : Y t = Y s) (mem : ∀ i ∈ kept s l, Mem t i)
    (sg : ∀ i, Mem t i → (Neg t i ↔ Neg s i))
    (up : ∀ i j, Mem t i → Mem t j → U s i < U s j → U t i < U t j)
    (down : ∀ i j, Mem t i → Mem t j → V s i < V s j → V t i < V t j) :
    ∃ a b, Values s l a b := by
  obtain ⟨f,bound,left,right⟩ := h
  let a := score f (signAt t.1)
  let b := score f (signAt t.2)
  change SortedOne ((names t.1).map a) at left
  change SortedOne ((names t.2).map b) at right
  refine ⟨a,b,?_,?_,?_,?_,?_,?_⟩
  · rw [←tx]; exact first left
  · rw [←ty]; exact first right
  · intro i _
    have bounds := bound i
    simp only [a,score]
    split <;> omega
  · intro i hi
    rw [←sg i (mem i hi)]
    cases e : signAt t.1 i <;> cases d : signAt t.2 i <;>
      simp [Neg,Negative.negative,forget,strip,a,b,score,e,d]
  · intro i hi j hj lt
    exact ordered left (mem i hi) (mem j hj) (up i j (mem i hi) (mem j hj) lt)
  · intro i hi j hj lt
    exact ordered right (vt.2.mem_iff.mp (mem i hi)) (vt.2.mem_iff.mp (mem j hj))
      (down i j (mem i hi) (mem j hj) lt)


theorem read_values (v : Proper s) (sub : ∀ i ∈ l, Mem s i) (h : conditionA (cut s l)) :
    ∃ a b, Values s l a b := by
  apply project_values (cut_valid v l) h (cut_x v l) (cut_y v l)
  · intro i hi
    exact (mem_cut s l i).mpr ⟨sub_kept v sub i hi,hi⟩
  · exact fun _ hi => cut_neg v hi
  · exact fun _ _ hi hj => (cut_u hi hj).mpr
  · exact fun _ _ hi hj => (cut_v v hi hj).mpr

end Qwe.Rauzy.Select
