import Qwe.Rauzy

/-! Splitting a directed path at its first event or its first or last
    visit to a designated set of states. Both ends count as visits. -/
namespace Qwe.Rauzy

inductive Along (P : State → Prop) : State → List Act → State → Prop where
  | nil {s : State} : P s → Along P s [] s
  | cons {s t u : State} {a : Act} {as : List Act} :
      P s → Move s a t → Along P t as u → Along P s (a::as) u

namespace Along
variable {P Q : State → Prop} {s t u : State} {as bs : List Act}

theorem path (h : Along P s as t) : Path s as t := by
  induction h with
  | nil => exact .nil _
  | cons _ d _ ih => exact .cons d ih

theorem start (h : Along P s as t) : P s := by cases h <;> assumption

theorem last (h : Along P s as t) : P t := by
  induction h with
  | nil h => exact h
  | cons _ _ _ ih => exact ih

theorem imp (h : Along P s as t) (f : ∀ z, P z → Q z) : Along Q s as t := by
  induction h with
  | nil p => exact .nil (f _ p)
  | cons p d _ ih => exact .cons (f _ p) d ih

theorem firstAction (h : Along P s as t) (F : Act → Bool) :
    (∀ a ∈ as, F a = false) ∨
    ∃ x y a us vs, as = us ++ a :: vs ∧ Along P s us x ∧
      (∀ b ∈ us, F b = false) ∧ Move x a y ∧ F a = true ∧ Along P y vs t := by
  induction h with
  | nil => exact .inl (by simp)
  | @cons s x t a as hs d tail ih =>
    cases e : F a with
    | true => exact .inr ⟨s,x,a,[],as,rfl,.nil hs,by simp,d,e,tail⟩
    | false =>
      have ext {l : List Act} (m : ∀ b ∈ l, F b = false) : ∀ b ∈ a :: l, F b = false := by
        intro b hb
        rcases List.mem_cons.mp hb with rfl | hb
        · exact e
        · exact m b hb
      rcases ih with ok | ⟨u,v,b,l,r,rfl,p,k,q,tb,j⟩
      · exact .inl (ext ok)
      · exact .inr ⟨u,v,b,a::l,r,rfl,.cons hs d p,ext k,q,tb,j⟩

/-- State predicates are checked just outside the marked interval.
    A visit at the initial state has an empty preceding segment. -/
theorem firstState (h : Along P s as t) (Q : State → Prop) :
    Along (fun u => P u ∧ ¬Q u) s as t ∨
    ∃ x vs, Q x ∧ Along P x vs t ∧ vs.length ≤ as.length ∧
      (s = x ∨ ∃ y us a, Along (fun u => P u ∧ ¬Q u) s us y ∧ Move y a x) := by
  induction h with
  | @nil s hs =>
    by_cases q : Q s
    · exact .inr ⟨s,[],q,.nil hs,Nat.le_refl _,.inl rfl⟩
    · exact .inl (.nil ⟨hs,q⟩)
  | @cons s y t a as hs d tail ih =>
    by_cases q : Q s
    · exact .inr ⟨s,_,q,.cons hs d tail,Nat.le_refl _,.inl rfl⟩
    rcases ih with ok | ⟨x,vs,qx,v,len,pre⟩
    · exact .inl (.cons ⟨hs,q⟩ d ok)
    refine .inr ⟨x,vs,qx,v,Nat.le_succ_of_le len,.inr ?_⟩
    rcases pre with rfl | ⟨z,us,b,p,f⟩
    · exact ⟨s,[],a,.nil ⟨hs,q⟩,d⟩
    · exact ⟨z,a::us,b,.cons ⟨hs,q⟩ d p,f⟩

theorem lastState (h : Along P s as t) (Q : State → Prop) :
    Along (fun u => P u ∧ ¬Q u) s as t ∨
    ∃ x us, Q x ∧ Along P s us x ∧
      (x = t ∨ ∃ y a vs, Move x a y ∧ Along (fun u => P u ∧ ¬Q u) y vs t) := by
  induction h with
  | @nil s hs =>
    by_cases q : Q s
    · exact .inr ⟨s,[],q,.nil hs,.inl rfl⟩
    · exact .inl (.nil ⟨hs,q⟩)
  | @cons s y t a as hs d tail ih =>
    rcases ih with ok | ⟨x,us,qx,p,k⟩
    · by_cases q : Q s
      · exact .inr ⟨s,[],q,.nil hs,.inr ⟨y,a,as,d,ok⟩⟩
      · exact .inl (.cons ⟨hs,q⟩ d ok)
    · exact .inr ⟨x,a::us,qx,.cons hs d p,k⟩

end Along

end Qwe.Rauzy
