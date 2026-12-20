import Qwe.SevenHidden
import Qwe.SevenSplice
import Qwe.SevenNonparallel
import Qwe.SevenSeparate

/-! §9.5. Each subset of the hidden pairs is a forest. Add the pairs
one by one. Each addition joins two disjoint components and removes two
points. Summing the half-lengths gives one plus the total of ℓᵢ−1. -/
namespace Qwe.Rauzy.Seven.Forest
open Diagram Inversion Marked
open scoped Classical
variable {F G : Frame} {m : Place} {s t u : State} {x y a b : Point} {es : List Nat} {i : Nat}

abbrev C (F : Frame) (m : Place) (es : List Nat) (x : Point) :=
  Joined F m (fun i => i ∈ es) x

noncomputable def points (F : Frame) (m : Place) (es : List Nat) (x : Point) :=
  F.points.countP fun z => decide (C F m es x z)

noncomputable def removed (F : Frame) (m : Place) (es : List Nat) (x : Point) :=
  es.countP fun i => decide (C F m es x (m i false))

noncomputable def excess (F : Frame) (cs : List Point) :=
  (cs.map (fun z => half F z - 1)).sum

private theorem more {A B : Nat → Prop} (sub : ∀ i, A i → B i)
    (path : Joined F m A x y) : Joined F m B x y := by
  induction path with
  | cycle h => exact .cycle h
  | pair h => exact .pair (sub _ h)
  | symm _ ih => exact ih.symm
  | trans _ _ ih jh => exact ih.trans jh

private theorem next {P : Point → Prop}
    (old : ∀ ⦃x y⦄, C F m es x y → (P x ↔ P y))
    (link : P (m i false) ↔ P (m i true)) (path : C F m (i::es) x y) : P x ↔ P y := by
  induction path with
  | cycle h => exact old (.cycle h)
  | @pair k h =>
    rcases List.mem_cons.mp h with rfl|h
    · exact link
    · exact old (.pair h)
  | symm _ ih => exact ih.symm
  | trans _ _ ih jh => exact ih.trans jh

private theorem stay (a : ¬C F m es x (m i false)) (b : ¬C F m es x (m i true)) :
    C F m (i::es) x = C F m es x := by
  funext z
  apply propext
  constructor
  · intro path
    apply (next (P := C F m es x) _ (iff_of_false a b) path).mp (.cycle (.self _))
    intro y w p
    exact ⟨fun h => h.trans p,fun h => h.trans p.symm⟩
  · exact more fun _ m => List.mem_cons_of_mem _ m

private theorem unite (pa : C F m es x a)
    (ab : (a = m i false ∧ b = m i true) ∨ (b = m i false ∧ a = m i true)) :
    C F m (i::es) x = fun z => C F m es x z ∨ C F m es b z := by
  have jump : C F m (i::es) a b := by
    rcases ab with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact .pair List.mem_cons_self
    · exact .symm (.pair List.mem_cons_self)
  have start : C F m (i::es) x a := more (fun _ m => List.mem_cons_of_mem _ m) pa
  let P z := C F m es x z ∨ C F m es b z
  have hit : P (m i false) ↔ P (m i true) := by
    have h : P a ↔ P b := iff_of_true (.inl pa) (.inr (.cycle (.self _)))
    rcases ab with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact h
    · exact h.symm
  funext z
  apply propext
  constructor
  · intro path
    apply (next (P := P) _ hit path).mp (.inl (.cycle (.self _)))
    intro y w p
    exact ⟨fun h => h.imp (·.trans p) (·.trans p),fun h => h.imp (·.trans p.symm) (·.trans p.symm)⟩
  · rintro (h|h)
    · exact more (fun _ m => List.mem_cons_of_mem _ m) h
    · exact (start.trans jump).trans (more (fun _ m => List.mem_cons_of_mem _ m) h)

private theorem disjoint_sum {α : Type} (l : List α) (f : α → Point)
    (apart : ¬C F m es x b) :
    (l.countP fun z => @decide (C F m es x (f z) ∨ C F m es b (f z)) (Classical.propDecidable _)) =
    (l.countP fun z => decide (C F m es x (f z))) +
    (l.countP fun z => decide (C F m es b (f z))) := by
  induction l with
  | nil => rfl
  | cons z l ih =>
    simp only [List.countP_cons,ih,decide_eq_true_eq]
    by_cases h : C F m es x (f z)
    · have no : ¬ C F m es b (f z) := fun q => apart (h.trans q.symm)
      simp [h,no,Nat.add_assoc,Nat.add_comm]
    · simp [h,Nat.add_assoc]

/-- The list cs contains one point on each of the original cycles in
this component. All counts refer to the original point set. -/
def Account (F : Frame) (m : Place) (es : List Nat) (x : Point) (cs : List Point) : Prop :=
  x ∈ cs ∧ cs.Pairwise (fun a b => ¬Connected F a b) ∧
  (∀ z, C F m es x z ↔ ∃ a ∈ cs, Connected F a z) ∧
  cs.length = removed F m es x + 1 ∧
  points F m es x = 2 * (removed F m es x + 1 + excess F cs)

private theorem merge {l r : List Point}
    (left : Account F m es x l) (right : Account F m es b r) (pa : C F m es x a)
    (ab : (a = m i false ∧ b = m i true) ∨ (b = m i false ∧ a = m i true))
    (sep : ¬C F m es (m i false) (m i true)) :
    Account F m (i::es) x (l++r) := by
  obtain ⟨hx,nl,hl,sl,cl⟩ := left
  obtain ⟨hb,nr,hr,sr,cr⟩ := right
  have apart : ¬C F m es x b := by
    intro h
    have q := pa.symm.trans h
    rcases ab with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact sep q
    · exact sep q.symm
  have step := unite pa ab
  have count : points F m (i::es) x = points F m es x + points F m es b := by
    unfold points
    rw [step]
    exact disjoint_sum _ id apart
  have add : removed F m (i::es) x = removed F m es x + removed F m es b + 1 := by
    have touch : C F m es x (m i false) ∨ C F m es b (m i false) := by
      rcases ab with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact .inl pa
      · exact .inr (.cycle (.self _))
    unfold removed
    rw [step,List.countP_cons]
    simp only [decide_eq_true_eq,ite_eq_left touch]
    exact congrArg (·+1) (disjoint_sum es (fun j => m j false) apart)
  have plus : excess F (l++r) = excess F l + excess F r := by simp [excess]
  refine ⟨List.mem_append_left _ hx,List.pairwise_append.mpr ⟨nl,nr,?_⟩,?_,
    by rw [List.length_append]; omega,by omega⟩
  · intro y hy z hz h
    have one := (hl _).mpr ⟨y,hy,h⟩
    have two := (hr _).mpr ⟨z,hz,.self _⟩
    exact apart (one.trans two.symm)
  · intro z
    simp only [step,hl,hr]
    constructor
    · rintro (⟨a,h,c⟩|⟨a,h,c⟩)
      · exact ⟨_,List.mem_append_left _ h,c⟩
      · exact ⟨_,List.mem_append_right _ h,c⟩
    · rintro ⟨a,h,c⟩
      exact (List.mem_append.mp h).imp (fun m => ⟨a,m,c⟩) (fun m => ⟨a,m,c⟩)

theorem component (v : Proper s) (d : Displays F m s) (r : Regular F)
    (p : Projects s t) (q : Q t) (six : mu s = 6)
    (nd : es.Nodup) (sub : ∀ i ∈ es, Hidden s t i) (hx : x ∈ F.points) :
    ∃ cs, Account F m es x cs := by
  induction es generalizing x with
  | nil =>
    have eq : C F m [] x = Connected F x := by
      funext z
      apply propext
      refine ⟨fun path => ?_,fun h => .cycle h⟩
      clear hx
      induction path with
      | cycle h => exact h
      | pair h => contradiction
      | symm _ ih => exact ih.symm
      | trans _ _ ih jh => exact ih.trans jh
    obtain ⟨a,b⟩ := cycle_size d r hx
    refine ⟨[x],List.mem_cons_self,by simp,by simp [eq],rfl,?_⟩
    rw [points,eq,a]
    simp [removed,excess]
    omega
  | cons i es ih =>
    have hid := sub i List.mem_cons_self
    obtain ⟨miss,tail⟩ := List.nodup_cons.mp nd
    have all : ∀ j ∈ es, Hidden s t j := fun _ h => sub _ (List.mem_cons_of_mem _ h)
    have sep : ¬ C F m es (m i false) (m i true) := by
      intro h
      exact hidden_bridge v d r p q six hid (more
        (fun j m => ⟨all j m,fun e => miss (e ▸ m)⟩) h)
    obtain ⟨l,left⟩ := ih tail all hx
    by_cases a : C F m es x (m i false)
    · obtain ⟨w,right⟩ := ih tail all (hid.points v d r true)
      exact ⟨l++w,merge left right a (.inl ⟨rfl,rfl⟩) sep⟩
    by_cases b : C F m es x (m i true)
    · obtain ⟨w,right⟩ := ih tail all (hid.points v d r false)
      exact ⟨l++w,merge left right b (.inr ⟨rfl,rfl⟩) sep⟩
    have eq := stay a b
    have same : removed F m (i::es) x = removed F m es x := by
      unfold removed
      rw [eq,List.countP_cons,ite_eq_right (fun e => a (of_decide_eq_true e)),Nat.add_zero]
    have n : points F m (i::es) x = points F m es x := by unfold points; rw [eq]
    refine ⟨l,?_⟩
    unfold Account
    rw [same,n,eq]
    exact left

/-- Deleting the pairs in the component leaves half-length
1 + ∑ (ℓᵢ−1), and can never shorten the original cycle through x. -/
theorem subforest (v : Proper s) (d : Displays F m s) (r : Regular F)
    (p : Projects s t) (q : Q t) (six : mu s = 6)
    (nd : es.Nodup) (sub : ∀ i ∈ es, Hidden s t i) (hx : x ∈ F.points) :
    ∃ cs, Account F m es x cs ∧
      (points F m es x - 2*removed F m es x)/2 = 1 + excess F cs ∧
      2 * half F x + 2*removed F m es x ≤ points F m es x := by
  obtain ⟨cs,acc⟩ := component v d r p q six nd sub hx
  obtain ⟨l,r,rfl⟩ := List.mem_iff_append.mp acc.1
  have le : half F x - 1 ≤ excess F (l ++ x :: r) := by
    simp [excess]
    omega
  have n := acc.2.2.2.2
  exact ⟨_,acc,by omega,by omega⟩

end Qwe.Rauzy.Seven.Forest
