import Qwe.NearGroups

/-! A canonical numbering of the last remaining middle group, with
the reference signs and every directed gap retained. -/
namespace Qwe.Rauzy.Near
namespace Sections

private def swap (i j k : Nat) := if k = i then j else if k = j then i else k

private theorem twice (i j k : Nat) : swap i j (swap i j k) = k := by
  by_cases a : k = i
  · subst k; by_cases b : j = i <;> simp [swap,b]
  by_cases b : k = j
  · subst k; simp [swap,a]
  simp [swap,a,b]

theorem renumber {u v : List Nat} (a : u.Nodup) (b : v.Nodup) (len : u.length = v.length) :
    ∃ f : Nat → Nat, (∀ i j, f i = f j → i = j) ∧ (∀ j, ∃ i, f i = j) ∧ u.map f = v := by
  induction u generalizing v with
  | nil =>
    have e : v = [] := List.eq_nil_of_length_eq_zero len.symm
    exact ⟨id,fun _ _ e => e,fun i => ⟨i,rfl⟩,e.symm⟩
  | cons x u ih =>
    cases v with
    | nil => contradiction
    | cons y v =>
      obtain ⟨nx,tx⟩ := List.nodup_cons.mp a
      obtain ⟨ny,ty⟩ := List.nodup_cons.mp b
      obtain ⟨f,inj,sur,rfl⟩ := ih tx ty (Nat.succ.inj len)
      let t := swap (f x) y
      have inv (i : Nat) : t (t i) = i := twice _ _ _
      refine ⟨t ∘ f,fun i j e => inj i j ((inv _).symm.trans
        ((congrArg t e).trans (inv _))),?_,?_⟩
      · intro j
        obtain ⟨i,e⟩ := sur (t j)
        exact ⟨i,(congrArg t e).trans (inv _)⟩
      rw [List.map_cons,Function.comp_apply,show t (f x) = y by simp [t,swap]]
      congr 1
      apply List.map_congr_left
      intro i m
      have e : f i ≠ f x := fun e => nx ((inj i x e) ▸ m)
      have g : f i ≠ y := fun g => ny (List.mem_map.mpr ⟨i,m,g⟩)
      simp [t,swap,e,g]
end Sections

def canonical (n : Nat) : Row := (List.range' 5 n).map fun i => ⟨i,false,[]⟩

variable {t : State} {z : Bool} {v : Row}

private def sequence (z : Bool) (u : List Nat) : List Nat :=
  0 :: ((if z then [1] else []) ++ 2 :: (u ++ [3,4]))

private theorem fresh (z : Bool) (n : Nat) : (sequence z (List.range' 5 n)).Nodup := by
  have fresh (x : Nat) (h : x < 5) : x ∉ List.range' 5 n :=
    fun m => Nat.not_le_of_gt h (List.mem_range'_1.mp m).1
  have nd : (List.range' 5 n).Nodup := List.nodup_range' _
  cases z <;> simp [sequence,List.nodup_append,nd,fresh _ (by decide : 0 < 5),
    fresh _ (by decide : 1 < 5),fresh _ (by decide : 2 < 5)] <;>
    intro x hx <;> omega

private theorem anchors {f : Nat → Nat} {l r : List Nat}
    (h : (sequence z l).map f = sequence z r) (len : l.length = r.length) :
    f 0 = 0 ∧ (z = true → f 1 = 1) ∧ f 2 = 2 ∧ f 3 = 3 ∧ f 4 = 4 ∧ l.map f = r := by
  cases z <;> simp [sequence] at h ⊢
  · obtain ⟨a,b,e⟩ := h
    obtain ⟨u,v⟩ := List.append_inj e (by simp [len])
    simp at v
    exact ⟨a,b,v.1,v.2,u⟩
  · obtain ⟨a,b,c,e⟩ := h
    obtain ⟨u,v⟩ := List.append_inj e (by simp [len])
    simp at v
    exact ⟨a,b,c,v.1,v.2,u⟩

theorem canonical_normal (p : Proper t) (h : blank t = normal z v)
    (pos : ∀ x ∈ v, x.sign = false) :
    ∃ w, Equivalent t w ∧ blank w = normal z (canonical v.length) := by
  have ok := ((blank_valid t).mpr p.1).1
  rw [h] at ok
  have nd : (sequence z (names v)).Nodup := by
    cases z <;> simpa [normal,sequence,names,A,B₀,C₀,D,Z] using ok
  have len : (names v).length = (List.range' 5 v.length).length := by simp [names]
  obtain ⟨f,inj,sur,e⟩ := Sections.renumber nd (fresh z v.length) (by simp [sequence,len])
  obtain ⟨a,b,c,d,k,g⟩ := anchors e len
  let δ := fun _ : Nat => false
  refine ⟨rename f δ t,⟨f,δ,inj,sur,rfl⟩,?_⟩
  have mv : v.map (paint f δ) = canonical v.length := by
    unfold canonical
    rw [←g,names,List.map_map,List.map_map]
    apply List.map_congr_left
    intro i m
    have mem : i ∈ (blank t).1 := by rw [h]; simp [normal,m]
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp mem
    have sx : x.sign = false := pos (blankCell x) m
    simp [Function.comp_def,paint,δ,sx,blankCell]
  have same : blank (rename f δ t) = rename f δ (blank t) := by
    simp only [blank,rename,List.map_map]; rfl
  rw [same,h]
  have opt : (if z then [Z] else []).map (paint f δ) = (if z then [Z] else []) := by
    cases z <;> simp [Z,paint,δ] at b ⊢
    exact b
  simp only [rename,normal,List.map_cons,List.map_append,List.map_reverse,List.map_nil,mv,opt]
  simp [paint,A,B₀,B₁,C₀,C₁,D,a,c,d,k,δ]

end Qwe.Rauzy.Near
