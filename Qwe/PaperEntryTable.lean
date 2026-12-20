import Qwe.PaperEntryDistance
import Qwe.PaperCuts

/-! Appendix A.3, exact maxima. The upper bound follows by assigning
a reverse layer to every row in the union. Each specified witness
lies outside the preceding layer. -/
namespace Qwe.Entry.Distance
open Local

private theorem ord_len {n : Nat} {p : List Nat} (h : p ∈ orders n) : p.length = n := by
  induction n generalizing p with
  | zero => simp [orders] at h; simp [h]
  | succ n ih =>
    obtain ⟨s,m,v⟩ := List.mem_flatMap.mp h
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp v
    simp only [List.length_append,List.length_take,List.length_cons,List.length_drop,ih m]
    omega

private theorem signed_len {p : Row} {l : List Nat} (h : p ∈ signedTails l) :
    p.length = l.length := by
  induction l generalizing p with
  | nil => simp [signedTails] at h; simp [h]
  | cons x l ih =>
    simp only [signedTails] at h
    split at h
    · obtain ⟨u,hu,rfl⟩ := List.mem_map.mp h
      exact congrArg Nat.succ (ih hu)
    rcases List.mem_append.mp h with h|h <;>
      obtain ⟨u,hu,rfl⟩ := List.mem_map.mp h <;> exact congrArg Nat.succ (ih hu)

theorem six_fail : ((required 6).filter (fun p => !hasA p)).length = 3848 := by
  rw [List.filter_eq_self.mpr]
  · exact checked6.2
  intro p h
  obtain ⟨l,m,hit⟩ := List.mem_flatMap.mp h
  have len := ord_len m
  cases l with
  | nil => cases hit
  | cons x l =>
    rw [rows] at hit
    split at hit
    · obtain ⟨m,ok⟩ := List.mem_filter.mp hit
      obtain ⟨s,mem,rfl⟩ := List.mem_map.mp m
      have sz := signed_len mem
      simp only [List.length_cons] at len
      simpa [qualifies,extraCases,sz,len] using ok
    cases hit

theorem failure_counts :
    [4,5,6].map (fun n => ((required n).filter (fun p => !hasA p)).length) =
    [8,196,3848] := by
  simp only [List.map_cons,List.map_nil,failures.1,failures.2,six_fail]

private theorem examples : Eligible 4 p4 ∧ Eligible 5 p5 ∧ Eligible 6 p6 := by
  unfold Eligible
  decide +kernel

def Sharp (n d : Nat) : Prop :=
  (∀ p ∈ required n, layer d p = true) ∧
  (∃ p ∈ required n, ∀ j < d, layer j p = false)

private theorem exact_max {n d : Nat} {p : Row} (h : Eligible n p)
    (all : AllGoals (required n) (d+1)) (outside : layer d p = false) :
    Sharp n (d+1) := by
  refine ⟨fun q m => (reverse_bfs _ _).mpr (all q m),p,included h,?_⟩
  intro j lt
  cases e : layer j p with
  | false => rfl
  | true =>
    obtain ⟨r,i,k,le,path,eq⟩ := (reverse_bfs _ _).mp e
    have hit := (reverse_bfs d p).mpr ⟨r,i,k,by omega,path,eq⟩
    simp [outside] at hit

theorem maxima : Sharp 4 6 ∧ Sharp 5 10 ∧ Sharp 6 14 :=
  ⟨exact_max examples.1 checked4.1 far4,exact_max examples.2.1 checked5.1 far5,
   exact_max examples.2.2 checked6.1 far6⟩

theorem entry_table :
    [4,5,6].map (fun n => ((required n).filter (fun p => !hasA p)).length) = [8,196,3848] ∧
    (required 4).length = 12 ∧ (required 5).length = 212 ∧ (required 6).length = 3848 ∧
    Sharp 4 6 ∧ Sharp 5 10 ∧ Sharp 6 14 :=
  ⟨failure_counts,testCounts.1,testCounts.2.1,testCounts.2.2,maxima⟩

end Qwe.Entry.Distance
