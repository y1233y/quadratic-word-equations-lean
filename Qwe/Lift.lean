import Qwe.LiftMove

/-! Lemma 14. Lift directed paths without increasing the number of runs. -/
namespace Qwe.Rauzy

/-- The projected winning side is repeated between one and n times
per move, in order. -/
inductive Stretches (n : Nat) : List Bool → List Bool → Prop where
  | nil : Stretches n [] []
  | cons {ds es : List Bool} {k : Nat} (b : Bool) (pos : 0 < k) (cap : k ≤ n)
      (tail : Stretches n ds es) :
      Stretches n (b::ds) (List.replicate k b ++ es)

namespace Stretches
variable {n : Nat} {ds es : List Bool} {as bs : List Act}

private def count : List Bool → Nat
  | [] => 0
  | [_] => 1
  | a::b::more => (if a = b then 0 else 1) + count (b::more)

private theorem count_eq (as : List Act) : count (as.map Prod.fst) = runs as := by
  induction as with
  | nil => rfl
  | cons a as ih =>
    cases as with
    | nil => rfl
    | cons b bs =>
      rw [List.map_cons,List.map_cons,count,runs]
      exact congrArg (_ + ·) ih

private theorem repeat_count (k : Nat) (b : Bool) (es : List Bool) :
    count (List.replicate (k+1) b ++ es) = count (b::es) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [List.replicate_succ,List.cons_append,List.replicate_succ,List.cons_append,
      count,ite_eq_left rfl,Nat.zero_add]
    simpa only [List.replicate_succ,List.cons_append] using ih

private theorem counts (h : Stretches n ds es) :
    count es = count ds ∧ ∀ a, count (a::es) = count (a::ds) := by
  induction h with
  | nil => exact ⟨rfl,fun _ => rfl⟩
  | @cons ds es k b pos cap tail ih =>
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt pos)
    have cost := (repeat_count k b es).trans (ih.2 b)
    refine ⟨cost,fun a => ?_⟩
    rw [List.replicate_succ,List.cons_append] at cost ⊢
    exact congrArg ((if a = b then 0 else 1) + ·) cost

theorem runs_eq (h : Stretches n (as.map Prod.fst) (bs.map Prod.fst)) : runs bs = runs as := by
  rw [← count_eq,← count_eq]
  exact h.counts.1

theorem length (h : Stretches n ds es) : ds.length ≤ es.length ∧ es.length ≤ ds.length * n := by
  induction h with
  | nil => simp
  | cons b pos cap _ ih =>
    rw [List.length_append,List.length_cons,List.length_replicate,Nat.succ_mul]
    omega

end Stretches

variable {s t : State} {as : List Act}

theorem Path.lift_stretches (p : Path s as t) (d : Expansion) (v : Valid (expandState d s)) :
    ∃ bs, Path (expandState d s) bs (expandState d t) ∧
      Stretches (expandState d s).1.length (as.map Prod.fst) (bs.map Prod.fst) := by
  induction p with
  | nil => exact ⟨[],.nil _,.nil⟩
  | cons h _ ih =>
    obtain ⟨j,lo,hi,bs,q,r⟩ := Lift.move d h v
    obtain ⟨cs,u,g⟩ := ih (q.valid v)
    rw [← q.length] at g
    refine ⟨_,q.append u,?_⟩
    rw [List.map_append,r,List.map_cons]
    exact .cons _ lo hi g

/-- The full path has the exact expanded endpoint, identical run count
and length at most n times the projected length. -/
theorem Path.lift (p : Path s as t) (d : Expansion) (v : Valid (expandState d s)) :
    ∃ bs, Path (expandState d s) bs (expandState d t) ∧ runs bs = runs as ∧
      as.length ≤ bs.length ∧ bs.length ≤ as.length * (expandState d s).1.length := by
  obtain ⟨bs,q,r⟩ := p.lift_stretches d v
  exact ⟨bs,q,r.runs_eq,by simpa using r.length⟩

end Qwe.Rauzy
