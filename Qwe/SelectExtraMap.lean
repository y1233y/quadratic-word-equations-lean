import Qwe.SelectBasic

/-! Normalization by changing the names and their reference signs.
Positions are unchanged. The comparison of the two signs at a given
name is independent of the choice of reference sign. -/
namespace Qwe.Rauzy.Select

variable {s t : State} {f : Nat → Nat} {i j : Nat} {l : List Nat}

structure Numbering (s t : State) (f : Nat → Nat) : Prop where
  inj : ∀ i j, f i = f j → i = j
  top : names t.1 = (names s.1).map f
  bot : names t.2 = (names s.2).map f
  neg : ∀ i, Mem s i → (Neg t (f i) ↔ Neg s i)

namespace Numbering

private theorem sign (u : Row) (nd : (names u).Nodup) (d : Nat → Bool)
    (inj : ∀ i j, f i = f j → i = j) (hi : i ∈ names u) :
    signAt ((u.map blankCell).map (paint f d)) (f i) = (signAt u i != d i) := by
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hi
  have nd' : (names ((u.map blankCell).map (paint f d))).Nodup := by
    rw [names_paint,show names (u.map blankCell) = names u by
      simp [names,List.map_map,blankCell,Function.comp_def]]
    exact List.Pairwise.map f (fun _ _ ne e => ne (inj _ _ e)) nd
  rw [signAt_mem nd hx]
  exact signAt_mem nd' (List.mem_map_of_mem (List.mem_map_of_mem hx))

theorem of_bare (v : Valid s) (e : Bare s t) : ∃ f, Numbering s t f := by
  obtain ⟨f,d,inj,_,eq⟩ := e
  have names_blank (u : Row) : names (u.map blankCell) = names u := by
    simp [names,List.map_map,blankCell,Function.comp_def]
  have signs (u : Row) : signAt (u.map blankCell) = signAt u := by
    funext i
    induction u with
    | nil => rfl
    | cons x u ih => simp [blankCell,signAt_cons,ih]
  have top : (s.1.map blankCell).map (paint f d) = t.1.map blankCell := congrArg Prod.fst eq
  have bot : (s.2.map blankCell).map (paint f d) = t.2.map blankCell := congrArg Prod.snd eq
  refine ⟨f,inj,?_,?_,?_⟩
  · simpa only [names_paint,names_blank] using (congrArg names top).symm
  · simpa only [names_paint,names_blank] using (congrArg names bot).symm
  · intro i hi
    simp only [Neg,Negative.negative,forget,strip]
    rw [← signs t.1,← signs t.2,← top,← bot,sign _ v.1 d inj hi,
      sign _ (v.2.nodup v.1) d inj (v.2.mem_iff.mp hi)]
    cases signAt s.1 i <;> cases signAt s.2 i <;> cases d i <;> decide

private theorem rank (num : Numbering s t f) (ns : List Nat) (i : Nat) :
    (ns.map f).idxOf (f i) = ns.idxOf i := by
  induction ns with
  | nil => rfl
  | cons x xs ih =>
    by_cases eq : x = i
    · simp [eq]
    have diff : f x ≠ f i := fun h => eq (num.inj _ _ h)
    simp [List.idxOf_cons,eq,diff,ih]

theorem mem (num : Numbering s t f) (hi : Mem s i) : Mem t (f i) := by
  rw [Mem,num.top]
  exact List.mem_map_of_mem hi

theorem x (num : Numbering s t f) (v : Proper s) : X t = f (X s) := by
  obtain ⟨_,_,p,_,_⟩ := heads v
  change (names t.1).headD 0 = _
  rw [num.top,p]; rfl

theorem y (num : Numbering s t f) (v : Proper s) : Y t = f (Y s) := by
  obtain ⟨_,_,_,p,_⟩ := heads v
  change (names t.2).headD 0 = _
  rw [num.bot,p]; rfl

theorem u (num : Numbering s t f) (i : Nat) : U t (f i) = U s i := by
  rw [U,num.top,num.rank]; rfl

theorem v (num : Numbering s t f) (i : Nat) : V t (f i) = V s i := by
  rw [V,num.bot,num.rank]; rfl

end Numbering

theorem Special.included (h : Special s l) : ∀ i ∈ l, Mem s i := by
  cases h <;> simp only [List.mem_cons,List.not_mem_nil,or_false] <;>
    simp only [Arm,Outer,Both,Other] at * <;> grind

theorem Special.unique (h : Special s l) (v : Proper s) : (kept s l).Nodup := by
  have ne := xy v
  cases h <;> simp only [kept,List.nodup_cons,List.mem_cons,List.not_mem_nil] <;>
    simp only [Arm,Outer,Both,Other,Edge] at * <;> grind

end Qwe.Rauzy.Select
