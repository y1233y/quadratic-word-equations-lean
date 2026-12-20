import Qwe.ChainsSigned

/-! Changes of identifiers and reference directions for expanded
chains. The same finite signed relabelling is used on both rows. -/
namespace Qwe.Rauzy.Chains.Deck

abbrev Pin := Nat × Bool

private def swap (i j k : Nat) := if k = i then j else if k = j then i else k

private theorem swap_swap (i j k : Nat) : swap i j (swap i j k) = k := by
  by_cases a : k = i
  · subst k; by_cases b : j = i <;> simp [swap,b]
  by_cases b : k = j
  · subst k; simp [swap,a]
  simp [swap,a,b]

def color (f : Nat → Nat) (d : Nat → Bool) (p : Pin) := (f p.1,p.2 != d p.1)

private theorem cells {xs ys : List Pin} (lx : (xs.map Prod.fst).Nodup)
    (ly : (ys.map Prod.fst).Nodup) (eq : xs.length = ys.length) :
    ∃ (f : Nat → Nat) (d : Nat → Bool), (∀ i j, f i = f j → i = j) ∧
      (∀ j, ∃ i, f i = j) ∧ xs.map (color f d) = ys := by
  induction xs generalizing ys with
  | nil =>
    cases ys
    · exact ⟨id,fun _ => false,fun _ _ e => e,fun j => ⟨j,rfl⟩,rfl⟩
    · cases eq
  | cons x xs ih =>
    cases ys with
    | nil => cases eq
    | cons y ys =>
      obtain ⟨nx,tx⟩ := List.nodup_cons.mp lx
      obtain ⟨ny,ty⟩ := List.nodup_cons.mp ly
      obtain ⟨f,d,hf,sf,rfl⟩ := ih tx ty (Nat.succ.inj eq)
      let t := swap (f x.1) y.1
      have inv (i : Nat) : t (t i) = i := swap_swap _ _ _
      let δ i := if i = x.1 then x.2 != y.2 else d i
      refine ⟨t ∘ f,δ,fun i j e => hf i j ((inv _).symm.trans
        ((congrArg t e).trans (inv _))),?_,?_⟩
      · intro j
        obtain ⟨i,e⟩ := sf (t j)
        exact ⟨i,(congrArg t e).trans (inv _)⟩
      · rw [List.map_cons]
        congr 1
        · simp [t,swap,color,δ]
        · apply List.map_congr_left
          intro z hz
          have e : z.1 ≠ x.1 := fun e => nx (List.mem_map.mpr ⟨z,hz,e⟩)
          have first : f z.1 ≠ f x.1 := fun eq => e (hf _ _ eq)
          have other : f z.1 ≠ y.1 :=
            fun eq => ny (List.mem_map.mpr ⟨_,List.mem_map_of_mem hz,eq⟩)
          simp [color,t,swap,δ,e,first,other]

variable {D E : Deck} {s : State} {b : Bool} {x : Cell}
  {f : Nat → Nat} {d : Nat → Bool}

def pattern (A : Deck) (i : Nat) :=
  (A.links i).map (fun x => (x.name,x.sign)) ++ [((A.last i).name,(A.last i).sign)]

private theorem names_pattern (A : Deck) (ns : List Nat) :
    ((ns.flatMap A.pattern).map Prod.fst) = ns.flatMap A.table := by
  induction ns with
  | nil => rfl
  | cons i ns ih =>
    rw [List.flatMap_cons,List.map_append,ih,List.flatMap_cons]
    simp [pattern,table,List.map_map,Function.comp_def]

private theorem len_pattern (A : Deck) (b : Bool) (c : Cell) :
    (readings (A.read b c)).length = (A.pattern c.name).length := by
  have eq := congrArg List.length (A.read_pins b c)
  simp only [readings,pins,List.length_map] at eq ⊢
  unfold pattern
  split at eq <;> simpa [Nat.add_comm] using eq

private theorem split_color {is : List Nat}
    (size : ∀ i ∈ is, (D.pattern i).length = (E.pattern i).length)
    (h : ((is.flatMap D.pattern).map (color f d)) = is.flatMap E.pattern) :
    ∀ i ∈ is, (D.pattern i).map (color f d) = E.pattern i := by
  induction is with
  | nil => simp
  | cons i is ih =>
    rw [List.flatMap_cons,List.map_append,List.flatMap_cons] at h
    obtain ⟨a,z⟩ := List.append_inj h ((List.length_map _).trans (size i List.mem_cons_self))
    intro j mem
    rcases List.mem_cons.mp mem with eq | hit
    · subst j; exact a
    · exact ih (fun k m => size k (List.mem_cons_of_mem _ m)) z _ hit

private theorem paint_pin (p : List Pin) (f : Nat → Nat) (d : Nat → Bool) :
    (Signed.bar p).map (color f d) = Signed.bar (p.map (color f d)) := by
  simp only [Signed.bar,List.map_map,List.map_reverse]
  congr 1
  apply List.map_congr_left
  intro t _
  simp only [Function.comp_apply,color]
  cases t.2 <;> cases d t.1 <;> rfl

private theorem eq_of_pins {u v : Row} (p : pins u = pins v)
    (r : readings u = readings v) : u = v := by
  induction u generalizing v with
  | nil => cases v <;> simp_all [pins]
  | cons x u ih =>
    cases v with
    | nil => cases p
    | cons y v =>
      obtain ⟨a,h⟩ := List.cons.inj p
      obtain ⟨c,q⟩ := List.cons.inj r
      have e : x = y := by
        rcases x with ⟨x,l,g⟩
        rcases y with ⟨y,k,t⟩
        obtain ⟨rfl,rfl⟩ := Prod.mk.inj a
        exact congrArg (Cell.mk x l) c
      rw [e,ih h q]

private theorem painted_cell
    (shape : (D.pattern x.name).map (color f d) = E.pattern x.name)
    (same : readings (D.read b x) = readings (E.read b x)) :
    (D.read b x).map (paint f d) = E.read b x := by
  apply eq_of_pins
  · rw [show pins ((D.read b x).map (paint f d)) =
        (pins (D.read b x)).map (color f d) by
          simp [pins,List.map_map,Function.comp_def,color,paint],read_pins,read_pins]
    cases x.sign
    · exact shape
    · exact (paint_pin ..).trans (congrArg Signed.bar shape)
  · exact (show readings ((D.read b x).map (paint f d)) = readings (D.read b x) from by
      simp [readings,List.map_map,Function.comp_def,paint]).trans same

private theorem painted_row {u : Row}
    (shape : ∀ i ∈ names u, (D.pattern i).map (color f d) = E.pattern i)
    (same : ∀ x ∈ u, readings (D.read b x) = readings (E.read b x)) :
    (u.flatMap (D.read b)).map (paint f d) = u.flatMap (E.read b) := by
  induction u with
  | nil => rfl
  | cons x u ih =>
    rw [List.flatMap_cons,List.map_append,List.flatMap_cons,
      painted_cell (shape x.name List.mem_cons_self) (same x List.mem_cons_self),
      ih (fun i m => shape i (List.mem_cons_of_mem _ m)) (fun y m => same y
        (List.mem_cons_of_mem _ m))]

theorem equiv (v : Valid s) (h : D.Disjoint s.1) (k : E.Disjoint s.1)
    (same : ∀ b x, x ∈ s.1 ∨ x ∈ s.2 →
      readings (D.read b x) = readings (E.read b x)) :
    Equivalent (D.expand s) (E.expand s) := by
  have size : ∀ i ∈ names s.1, (D.pattern i).length = (E.pattern i).length := by
    intro i hi
    obtain ⟨x,m,rfl⟩ := List.mem_map.mp hi
    rw [←len_pattern D false x,←len_pattern E false x,same false x (.inl m)]
  have eq : ∀ l : List Nat, l ⊆ names s.1 →
      (l.flatMap D.pattern).length = (l.flatMap E.pattern).length := by
    intro l
    induction l with
    | nil => exact fun _ => rfl
    | cons i l ih =>
      intro sub
      rw [List.flatMap_cons,List.flatMap_cons,List.length_append,List.length_append,
        size i (sub List.mem_cons_self),ih (fun _ m => sub (List.mem_cons_of_mem _ m))]
  obtain ⟨f,d,inj,sur,col⟩ := cells (by rw [names_pattern]; exact h)
    (by rw [names_pattern]; exact k) (eq _ (List.Subset.refl _))
  have shape := split_color size col
  exact ⟨f,d,inj,sur,Prod.ext (painted_row shape (fun x m => same false x (.inl m)))
    (painted_row (fun i hi => shape i (v.2.mem_iff.mpr hi)) (fun x m => same true x (.inr m)))⟩
end Qwe.Rauzy.Chains.Deck
