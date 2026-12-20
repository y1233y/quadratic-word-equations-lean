import Qwe.InducedData

/-! One run at the row level. The distinct-head condition is checked
backwards. Before each elementary move it follows from naming a
strictly later occurrence of the winner in a row without duplicates. -/
namespace Qwe.Rauzy.Return.Induced
open Plus

/-- The index records actual moves, including each letter rotated
by spin and each loser in the gap rule. -/
inductive Burst (u : Row) : Row → Row → Nat → Prop where
  | nil (v) : Burst u v v 0
  | cons {v w z} {i : Nat} : ((names v).Nodup → Win u v w) → Burst u w z i → Burst u v z (i+1)

/-- Both bounds refer to the very same path on the projection.
Each factor used in this construction moves at most one row length. -/
def Run (k : Nat) (s t : State) :=
  Valid s → Valid t ∧ (Distinct t → Distinct s ∧ ∃ as, Path s as t ∧ runs as ≤ k ∧ as.length ≤ k*s.1.length)

variable {u v w z : Row} {x y : Cell} {s t q : State} {k m n : Nat}

theorem Burst.trans (p : Burst u v w n) (q : Burst u w z m) : Burst u v z (m+n) := by
  induction p with
  | nil => exact q
  | cons a _ ih => exact .cons a (ih q)

theorem Burst.perm (p : Burst u v w n) (nd : (names v).Nodup) : (names v).Perm (names w) := by
  induction p with
  | nil => exact .rfl
  | cons a _ ih =>
    have b := (a nd).order
    exact b.trans (ih (b.nodup nd))

theorem start_diff (h : Win u v w) : Distinct (u,v) := by
  cases h with
  | pos n | neg n => exact ⟨_,_,_,_,rfl,rfl,n⟩

theorem Burst.real (p : Burst u v w n) (nd : (names v).Nodup) (d : Bool)
    (endd : Distinct (u,w)) : Distinct (u,v) ∧
      ∃ as, Path (if d then (v,u) else (u,v)) as (if d then (w,u) else (u,w)) ∧
        as.length = n ∧ ∀ a ∈ as, a.1 = d := by
  induction p with
  | nil =>
    exact ⟨endd,[],.nil _,by simp⟩
  | cons a _ ih =>
    have m := a nd
    obtain ⟨diff,as,q,len,solid⟩ := ih (m.order.nodup nd) endd
    refine ⟨start_diff m,⟨d,event _ d⟩::as,.cons ⟨?_,rfl⟩ q,by simp [len],?_⟩
    · cases d
      · exact .top m diff
      · exact .bottom m (SwapDistinct diff)
    · intro x h
      rcases List.mem_cons.mp h with rfl|h
      · rfl
      · exact solid _ h

theorem Burst.top (p : Burst u v w n)
    (short : n ≤ v.length := by simp only [List.length_append,List.length_cons]; omega) :
    Run 1 (u,v) (u,w) := by
  intro h
  have nd := h.2.nodup h.1
  refine ⟨⟨h.1,h.2.trans (p.perm nd)⟩,fun d => ?_⟩
  obtain ⟨g,as,q,len,f⟩ := p.real nd false d
  have eq : u.length = v.length := by simpa [names] using h.2.length_eq
  exact ⟨g,as,q,Solid.bound ⟨false,fun i m => by
    obtain ⟨a,u,rfl⟩ := List.mem_map.mp m
    exact f _ u⟩,by simpa [len,eq] using short⟩

theorem Burst.bottom (p : Burst u v w n)
    (short : n ≤ v.length := by simp only [List.length_append,List.length_cons]; omega) :
    Run 1 (v,u) (w,u) := by
  intro h
  have perm := p.perm h.1
  refine ⟨⟨perm.nodup h.1,perm.symm.trans h.2⟩,fun d => ?_⟩
  obtain ⟨g,as,q,len,f⟩ := p.real h.1 true (SwapDistinct d)
  exact ⟨SwapDistinct g,as,q,Solid.bound ⟨true,fun i m => by
    obtain ⟨a,u,rfl⟩ := List.mem_map.mp m
    exact f _ u⟩,by simpa [len] using short⟩

theorem Run.trans (p : Run k s t) (r : Run m t q) : Run (k+m) s q := by
  intro h
  obtain ⟨v,x⟩ := p h
  obtain ⟨a,y⟩ := r v
  refine ⟨a,fun d => ?_⟩
  obtain ⟨b,u,g,q,snd⟩ := y d
  obtain ⟨c,w,first,l,fst⟩ := x b
  refine ⟨c,_,first.append g,Nat.le_trans (runs_append_le _ _) (Nat.add_le_add l q),?_⟩
  rw [List.length_append,Nat.add_mul]
  rw [←first.length] at snd
  exact Nat.add_le_add fst snd

theorem Run.mono (p : Run k s t) (l : k ≤ m) : Run m s t := by
  intro h
  obtain ⟨v,r⟩ := p h
  refine ⟨v,fun d => ?_⟩
  obtain ⟨a,us,q,b,len⟩ := r d
  exact ⟨a,us,q,Nat.le_trans b l,Nat.le_trans len (Nat.mul_le_mul_right _ l)⟩

theorem Run.measured (p : Run k s t) (v : Valid s) (d : Distinct t) :
    ∃ as, Path s as t ∧ runs as ≤ k ∧ as.length ≤ k*s.1.length :=
  ((p v).2 d).2

theorem Run.cost (p : Run k s t) (v : Valid s) (d : Distinct t) : Cost k s t := by
  obtain ⟨as,r,b,_⟩ := p.measured v d
  exact (Cost.of_path r).mono b

theorem spin (x : Cell) (xs l m r : Row) (g : Signed.Row) :
    Burst (x::xs) (l ++ m ++ ⟨x.name,x.sign,g⟩::r) (m ++ l ++ ⟨x.name,x.sign,g⟩::r) l.length := by
  induction l generalizing m with
  | nil => simp; exact .nil _
  | cons y l ih =>
    let t : Cell := ⟨x.name,x.sign,g⟩
    rw [List.append_assoc,List.cons_append,List.append_assoc]
    refine .cons (w := (l++m) ++ y::t::r) ?_ ?_
    · rw [←List.append_assoc]
      intro nd
      apply Win.pos
      intro eq
      apply (List.nodup_cons.mp nd).1
      exact List.mem_map.mpr ⟨t,by simp [t],eq⟩
    · simpa [t,List.append_assoc] using ih (m ++ [y])

abbrev G := Signed.Row
def reverseCell (x : Cell) (g : G) : Cell := ⟨x.name,!x.sign,g⟩

theorem minus (x y : Cell) (xs m r : Row) (g : G) :
    Burst (x::xs) (y::(m ++ reverseCell x g::r))
      (m ++ reverseCell x (Signed.bar y.gap)::reverseCell y g::r) 1 := by
  refine .cons (fun nd => .neg ?_) (.nil _)
  intro eq
  apply (List.nodup_cons.mp nd).1
  exact List.mem_map.mpr ⟨reverseCell x g,by simp,eq⟩

end Qwe.Rauzy.Return.Induced
