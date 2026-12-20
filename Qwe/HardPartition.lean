import Qwe.HardSize

/-! X3C as a literal partition of the supplied universe. -/
namespace Qwe.Hard

def members (t : Triple) := [t.a,t.b,t.c]

def chosen (g : Nat → Bool) : Nat → List Triple → List Triple
  | _,[] => []
  | i,t::ts => if g i then t :: chosen g (i+1) ts else chosen g (i+1) ts

theorem chosen_sublist (g : Nat → Bool) (i : Nat) (ts : List Triple) :
    (chosen g i ts).Sublist ts := by
  induction ts generalizing i with
  | nil => exact .slnil
  | cons t ts ih =>
    rw [chosen]
    split
    · exact .cons_cons t (ih _)
    · exact .cons t (ih _)

theorem chosen_update (g : Nat → Bool) (j : Nat) (b : Bool) (i : Nat)
    (h : j < i) (ts : List Triple) :
    chosen (fun k => if k = j then b else g k) i ts = chosen g i ts := by
  induction ts generalizing i with
  | nil => rfl
  | cons t ts ih =>
    simp [chosen,(Nat.ne_of_lt h).symm,ih (i+1) (by omega)]

theorem choose_sublist {xs ys : List Triple} (p : xs.Sublist ys) (i : Nat) :
    ∃ g, chosen g i ys = xs := by
  induction p generalizing i with
  | slnil => exact ⟨fun _ => false,rfl⟩
  | cons t _ ih =>
    obtain ⟨g,h⟩ := ih (i+1)
    exact ⟨fun k => if k = i then false else g k,by rw [chosen,chosen_update _ _ _ _ (by omega)]; simp [h]⟩
  | cons_cons t _ ih =>
    obtain ⟨g,h⟩ := ih (i+1)
    exact ⟨fun k => if k = i then true else g k,by rw [chosen,chosen_update _ _ _ _ (by omega)]; simp [h]⟩

theorem degree_eq (g : Nat → Bool) (x i : Nat) (ts : List Triple) :
    degree g x i ts = ((chosen g i ts).flatMap members).count x := by
  induction ts generalizing i with
  | nil => simp [chosen,degree]
  | cons t ts ih =>
    cases h : g i
    · simp [degree,chosen,h,ih]
    have a := t.ab
    have b := t.ac
    have c := t.bc
    simp [degree,chosen,h,ih,covers,members,List.count_cons]
    grind

theorem partition_iff {n : Nat} {ts : List Triple} (h : Bounded n ts) :
    ExactCover n ts ↔ ∃ us : List Triple, us.Sublist ts ∧ (us.flatMap members).Perm (List.range n) := by
  constructor
  · rintro ⟨g,yes⟩
    refine ⟨_,chosen_sublist g 0 ts,List.perm_iff_count.mpr ?_⟩
    intro x
    rw [List.count_range]
    split
    next lt => rw [←degree_eq,yes x lt]
    next ge =>
      apply List.count_eq_zero.mpr
      intro m
      obtain ⟨t,hit,mem⟩ := List.mem_flatMap.mp m
      have := h t ((chosen_sublist _ _ _).subset hit)
      simp [members] at mem
      omega
  · rintro ⟨us,s,p⟩
    obtain ⟨g,hg⟩ := choose_sublist s 0
    refine ⟨g,fun x lt => ?_⟩
    rw [degree_eq,hg,List.perm_iff_count.mp p,List.count_range,ite_eq_left lt]

end Qwe.Hard
