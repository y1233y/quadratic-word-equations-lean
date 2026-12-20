import Qwe.SelectDefs

/-! Reading the three position classes and relative orders in the
normalized signed permutation used by Appendix A.3. -/
namespace Qwe.Rauzy.Select.Normal
open Finite

private def rank (p : Local.Row) (i : Nat) := (p.map Int.natAbs).idxOf i
private def rest (p : Local.Row) :=
  (p.map Int.natAbs).filter fun i => i != 1 && i != Local.firstName p
private def left (p : Local.Row) (i : Nat) := decide (i < Local.firstName p)
private def right (p : Local.Row) (i : Nat) := decide (rank p i < rank p 1)
private def arms (p : Local.Row) := (rest p).filter fun i => left p i != right p i
private def outs (p : Local.Row) := (rest p).filter fun i => !left p i && !right p i
private def inner (p : Local.Row) := (rest p).filter fun i => left p i && right p i
private def adj (p : Local.Row) (i j : Nat) := decide (i < j) != decide (rank p i < rank p j)
private def minus (p : Local.Row) (i : Nat) := p.contains (-Int.ofNat i)
private def before (p : Local.Row) (i j : Nat) :=
  if left p i then decide (i < j) else decide (rank p i < rank p j)

variable {p : Local.Row} {i j : Nat}

private theorem x (pos : 0 < p.length) : X (state p) = 1 := by
  cases p with
  | nil => contradiction
  | cons x p => simp [X,state,pair,Local.indices,List.range_succ_eq_map]

private theorem y (p : Local.Row) : Y (state p) = Local.firstName p := by
  simp only [Y,state,pair,row_names,Local.firstName]
  cases p <;> rfl

private theorem bottom (p : Local.Row) (i : Nat) : V (state p) i = rank p i := by
  simp only [V,state,pair,row_names,rank]

private theorem top (hi : Mem (state p) i) : U (state p) i + 1 = i := by
  simp only [Mem,state,pair,row_names,indices_top,Local.indices] at hi
  have eq := List.getElem_idxOf (List.idxOf_lt_length_of_mem hi)
  simp only [List.getElem_map,List.getElem_range] at eq
  simpa only [U,state,pair,row_names,indices_top,Local.indices] using eq

private theorem top_lt (hi : Mem (state p) i) (hj : Mem (state p) j) :
    i < j ↔ U (state p) i < U (state p) j := by
  have := top hi
  have := top hj
  omega

private theorem ymem (v : Valid (state p)) (pos : 0 < p.length) :
    Mem (state p) (Y (state p)) := by
  apply v.2.mem_iff.mpr
  cases p with
  | nil => contradiction
  | cons a p => exact List.mem_cons_self

private theorem left_iff (v : Valid (state p)) (pos : 0 < p.length) (hi : Mem (state p) i) :
    left p i = true ↔ Left (state p) i := by
  rw [left,decide_eq_true_eq,← y]
  exact top_lt hi (ymem v pos)

private theorem right_iff (pos : 0 < p.length) (i : Nat) :
    right p i = true ↔ Right (state p) i := by
  rw [right,decide_eq_true_eq,Right,bottom,bottom,x pos]

private theorem rest_mem (v : Valid (state p)) (pos : 0 < p.length)
    (h : Other (state p) i) : i ∈ rest p := by
  have m := v.2.mem_iff.mp h.1
  have a := h.2.1
  have b := h.2.2
  rw [x pos] at a
  rw [y] at b
  exact List.mem_filter.mpr ⟨by simpa only [state,pair,row_names] using m,
    by simp [a,b]⟩

private theorem arms_mem (v : Valid (state p)) (pos : 0 < p.length)
    (h : Arm (state p) i) : i ∈ arms p := by
  refine List.mem_filter.mpr ⟨rest_mem v pos h.1,?_⟩
  have l := left_iff v pos h.1.1
  have r := right_iff pos i
  have := h.2
  grind

private theorem outs_mem (v : Valid (state p)) (pos : 0 < p.length)
    (h : Outer (state p) i) : i ∈ outs p := by
  refine List.mem_filter.mpr ⟨rest_mem v pos h.1,?_⟩
  have l := left_iff v pos h.1.1
  have r := right_iff pos i
  have := h.2
  grind

private theorem inner_mem (v : Valid (state p)) (pos : 0 < p.length)
    (h : Both (state p) i) : i ∈ inner p := by
  exact List.mem_filter.mpr ⟨rest_mem v pos h.1,
    by simp [(left_iff v pos h.1.1).mpr h.2.1,(right_iff pos i).mpr h.2.2]⟩

private theorem adjacent (hi : Mem (state p) i) (hj : Mem (state p) j) :
    adj p i j = true ↔ Edge (state p) i j := by
  rw [Edge,bottom,bottom,←top_lt hi hj,adj]
  grind

private theorem precedes (v : Valid (state p)) (pos : 0 < p.length)
    (hi : Mem (state p) i) (hj : Mem (state p) j) :
    before p i j = true ↔ Pre (state p) i j := by
  rw [Pre,bottom,bottom,←top_lt hi hj,←left_iff v pos hi,before]
  cases left p i <;> simp

private theorem minus_iff (v : Valid (state p)) (hi : Mem (state p) i) :
    minus p i = true ↔ Neg (state p) i := by
  have upper (u : List Nat) :
      signAt ((u.map Int.ofNat).map cell) i = false := by
    induction u with
    | nil => rfl
    | cons x u ih =>
      rw [List.map_cons,List.map_cons,signAt_cons,ih]
      simp [cell,show ¬ (x : Int) < 0 by omega]
  have nd : (names (p.map cell)).Nodup := v.2.nodup v.1
  have hx : i ∈ p.map Int.natAbs := by
    simpa only [state,pair,row_names] using v.2.mem_iff.mp hi
  have pos : 0 < i := by have := top hi; omega
  rw [minus,List.contains_iff_mem]
  simp only [Neg,Negative.negative,forget,strip,state,pair,Local.top,upper]
  constructor
  · intro mem
    have neg : signAt (p.map cell) i = true := by
      have h := signAt_mem nd (List.mem_map_of_mem (f := cell) mem)
      simpa [cell,pos] using h
    simp [neg]
  · obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hx
    have h : signAt (p.map cell) z.natAbs = decide (z < 0) :=
      signAt_mem nd (List.mem_map_of_mem hz)
    simp only [h]
    intro e
    have ez : z < 0 := by simpa using e
    rw [show -Int.ofNat z.natAbs = z by change -(z.natAbs : Int) = z; omega]
    exact hz

private theorem check4 (len : p.length = 4) {w : Nat} (hw : w ∈ arms p)
    (h : (∃ z ∈ outs p, adj p w z = true ∧ minus p z = true) ∨
      (∃ z ∈ inner p, minus p z ≠ true ∧ minus p w = before p w z)) :
    Entry.extraCases p = true := by
  have hit : (arms p).any (fun w =>
      ((outs p).any fun z => adj p w z && minus p z) ||
      ((inner p).any fun z => !minus p z && minus p w == before p w z)) = true := by
    apply List.any_eq_true.mpr
    refine ⟨w,hw,?_⟩
    simpa using h
  simp only [Entry.extraCases,len,show (4 != 4 && 4 != 5) = false from rfl,
    show (4 == 4) = true from rfl,Bool.false_eq_true,ite_false,ite_true]
  exact hit

private theorem check5 (len : p.length = 5) {w : Nat} (hw : w ∈ arms p)
    (h : (∃ z ∈ outs p, ∃ t ∈ outs p, adj p z t = true ∧ adj p w z ≠ adj p w t) ∨
      (∃ z ∈ inner p, ∃ t ∈ inner p, z ≠ t ∧ minus p z = true ∧ minus p t = true ∧
        adj p z t ≠ true)) :
    Entry.extraCases p = true := by
  have hit : (arms p).any (fun w =>
      ((outs p).any fun z => (outs p).any fun t => adj p z t && adj p w z != adj p w t) ||
      ((inner p).any fun z => (inner p).any fun t =>
        z != t && minus p z && minus p t && !adj p z t)) = true := by
    apply List.any_eq_true.mpr
    refine ⟨w,hw,?_⟩
    simpa [and_assoc] using h
  simp only [Entry.extraCases,len,show (5 != 4 && 5 != 5) = false from rfl,
    show (5 == 4) = false from rfl,Bool.false_eq_true,ite_false]
  exact hit

theorem check {l : List Nat} (v : Valid (state p)) (h : Special (state p) l)
    (length : p.length = l.length + 2) : Entry.extraCases p = true := by
  have pos : 0 < p.length := by omega
  cases h with
  | outerNeg arm out edge neg =>
    exact check4 length (arms_mem v pos arm) (.inl ⟨_,outs_mem v pos out,
      (adjacent arm.1.1 out.1.1).mpr edge,(minus_iff v out.1.1).mpr neg⟩)
  | outerPair arm out tail edge link off =>
    refine check5 length (arms_mem v pos arm) (.inl ⟨_,outs_mem v pos out,_,
      outs_mem v pos tail,(adjacent out.1.1 tail.1.1).mpr edge,?_⟩)
    rw [(adjacent arm.1.1 out.1.1).mpr link]
    exact Ne.symm (fun e => off ((adjacent arm.1.1 tail.1.1).mp e))
  | same arm both tail ne neg neg' off =>
    exact check5 length (arms_mem v pos arm) (.inr ⟨_,inner_mem v pos both,_,
      inner_mem v pos tail,ne,(minus_iff v both.1.1).mpr neg,(minus_iff v tail.1.1).mpr neg',
      fun e => off ((adjacent both.1.1 tail.1.1).mp e)⟩)
  | positive arm both plus eq =>
    exact check4 length (arms_mem v pos arm) (.inr ⟨_,inner_mem v pos both,
      fun e => plus ((minus_iff v both.1.1).mp e),
      Bool.eq_iff_iff.mpr ((minus_iff v arm.1.1).trans (eq.trans
        (precedes v pos arm.1.1 both.1.1).symm))⟩)

end Qwe.Rauzy.Select.Normal
