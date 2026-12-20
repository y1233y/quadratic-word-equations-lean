import Qwe.FiniteRows

/-! Normalization used by the finite tests is a signed permutation.
A sequence of transpositions extends the assignment of positions in
the first row to all natural numbers, including the unused names. -/
namespace Qwe.Rauzy.Finite

private def swap (i j k : Nat) := if k = i then j else if k = j then i else k

private theorem twice (i j k : Nat) : swap i j (swap i j k) = k := by
  by_cases a : k = i
  · subst k
    by_cases b : j = i <;> simp [swap,b]
  by_cases b : k = j
  · subst k; simp [swap,a]
  simp [swap,a,b]

private def positive (n : Nat) : Cell := ⟨n,false,[]⟩

private theorem positive_cell (n : Nat) : cell (Int.ofNat n) = positive n := by
  simp [cell,positive,show ¬ (n : Int) < 0 by omega]

private theorem number {u : Local.Row} (nd : (u.map Int.natAbs).Nodup) (i : Nat) :
    ∃ (f : Nat → Nat) (d : Nat → Bool), (∀ x y, f x = f y → x = y) ∧
      (∀ y, ∃ x, f x = y) ∧
      (u.map cell).map (paint f d) = (List.range' i u.length).map positive := by
  induction u generalizing i with
  | nil => exact ⟨id,fun _ => false,fun _ _ e => e,fun x => ⟨x,rfl⟩,rfl⟩
  | cons x u ih =>
    obtain ⟨fresh,rest⟩ := List.nodup_cons.mp nd
    obtain ⟨f,d,hf,sf,tail⟩ := ih rest (i+1)
    let t := swap (f x.natAbs) i
    have inv (n : Nat) : t (t n) = n := twice _ _ _
    let b := fun n => if n = x.natAbs then decide (x < 0) else d n
    refine ⟨t ∘ f,b,fun p q e => hf p q ((inv _).symm.trans
      ((congrArg t e).trans (inv _))),?_,?_⟩
    · intro y
      obtain ⟨z,e⟩ := sf (t y)
      exact ⟨z,(congrArg t e).trans (inv _)⟩
    · rw [List.length_cons,List.range'_succ,List.map_cons,List.map_cons,List.map_cons,←tail]
      congr 1
      · simp [paint,positive,cell,t,swap,b]
      · apply List.map_congr_left
        intro c mem
        have ne : c.name ≠ x.natAbs := by
          intro e
          apply fresh
          rw [← row_names,← e]
          exact List.mem_map_of_mem mem
        have first : f c.name ≠ f x.natAbs := fun e => ne (hf _ _ e)
        have other : f c.name ≠ i := by
          have hv : paint f d c ∈ (List.range' (i+1) u.length).map positive :=
            tail ▸ List.mem_map_of_mem mem
          obtain ⟨n,hn,eq⟩ := List.mem_map.mp hv
          have lt := (List.mem_range'_1.mp hn).1
          have en : n = f c.name := congrArg Cell.name eq
          omega
        simp [paint,b,t,swap,first,other,ne]

private def flip (c : Cell) : Cell := ⟨c.name,!c.sign,c.gap⟩

private theorem neg (x : Int) (nz : x ≠ 0) : cell (-x) = flip (cell x) := by
  by_cases e : x < 0 <;> simp [cell,flip,e] <;> omega

private theorem lookup {f : Nat → Nat} {d : Nat → Bool} {u : Local.Row}
    {x : Int} {i : Nat} (pos : 0 < i)
    (eq : (u.map cell).map (paint f d) = (List.range' i u.length).map positive)
    (nz : ∀ y ∈ u, y ≠ 0) (mem : x.natAbs ∈ u.map Int.natAbs) :
    paint f d (cell x) = cell (Local.renameIn x u i) := by
  induction u generalizing i with
  | nil => contradiction
  | cons y u ih =>
    rw [List.length_cons,List.range'_succ,List.map_cons,List.map_cons,List.map_cons] at eq
    obtain ⟨head,tail⟩ := List.cons.inj eq
    by_cases same : x = y
    · subst x
      rw [head,Local.renameIn,ite_eq_left (by simp),positive_cell]
    by_cases opp : x = -y
    · rw [Local.renameIn,ite_eq_right (by simpa using same),ite_eq_left (by simpa using opp),opp,
        neg y (nz _ List.mem_cons_self),neg (Int.ofNat i) (by change (i : Int) ≠ 0; omega)]
      have rev : paint f d (flip (cell y)) = flip (paint f d (cell y)) := by
        simp only [paint,flip]
        cases (cell y).sign <;> cases d (cell y).name <;> rfl
      rw [rev,head,positive_cell]
    have different : x.natAbs ≠ y.natAbs :=
      fun e => (Int.natAbs_eq_natAbs_iff.mp e).elim same opp
    rw [Local.renameIn,ite_eq_right (by simpa using same),ite_eq_right (by simpa using opp)]
    exact ih (by omega) tail (fun z hz => nz z (List.mem_cons_of_mem _ hz))
      ((List.mem_cons.mp mem).resolve_left different)

theorem norm {u v : Local.Row} (ok : Valid (pair u v)) (nz : ∀ x ∈ u, x ≠ 0) :
    Equivalent (pair u v) (state (Local.normalize u v)) := by
  simp only [Valid,pair,row_names] at ok
  obtain ⟨f,d,hf,sf,eq⟩ := number ok.1 1
  have len : u.length = v.length := by simpa using ok.2.length_eq
  refine ⟨f,d,hf,sf,Prod.ext ?_ ?_⟩
  · change (u.map cell).map (paint f d) = (Local.top (Local.normalize u v).length).map cell
    rw [eq,len,List.range'_eq_map_range]
    simp only [Local.normalize,List.length_map,Local.top,Local.indices,List.map_map,
      Function.comp_def,positive_cell,Nat.add_comm 1,Nat.succ_eq_add_one]
  · change (v.map cell).map (paint f d) = (Local.normalize u v).map cell
    rw [Local.normalize,List.map_map,List.map_map]
    apply List.map_congr_left
    intro x mem
    exact lookup (by decide) eq nz (ok.2.mem_iff.mpr (List.mem_map_of_mem mem))

end Qwe.Rauzy.Finite
