import Qwe.SelectOrder

/-! §§8.2–8.3. Common suffix sets are complements of common prefix
sets. Restricting the latter to an irreducible base that keeps the two
heads must leave the whole base. -/
namespace Qwe.Rauzy.Select
variable {s : State} {i j k : Nat} {l r : List Nat}

theorem mem_initial (nd : l.Nodup) (m : i ∈ l) : i ∈ l.take k ↔ l.idxOf i < k := by
  rw [List.mem_take_iff_getElem]
  constructor
  · rintro ⟨j,h,rfl⟩
    rw [nd.idxOf_getElem]
    omega
  · intro lt
    have := List.idxOf_lt_length_of_mem m
    exact ⟨_,by omega,List.getElem_idxOf this⟩

/-- Equal suffix sets after the opposite heads give equal complementary
prefix sets. They contain both heads and hence cannot be proper. -/
theorem equal_tails_empty (v : Proper s)
    (same : ∀ i, Mem s i → (U s (Y s) < U s i ↔ V s (X s) < V s i)) :
    ∀ i, Mem s i → U s i ≤ U s (Y s) ∧ V s i ≤ V s (X s) := by
  have u : U s (Y s) < (names s.1).length := List.idxOf_lt_length_of_mem (y_mem v)
  have w : V s (X s) < (names s.2).length :=
    List.idxOf_lt_length_of_mem (v.1.2.mem_iff.mp (x_mem v))
  have eq : ((names s.1).take (U s (Y s)+1)).Perm
      ((names s.2).take (V s (X s)+1)) := by
    apply (List.perm_ext_iff_of_nodup (List.Pairwise.take v.1.1)
      (List.Pairwise.take (v.1.2.nodup v.1.1))).mpr
    intro a
    by_cases m : Mem s a
    · rw [mem_initial v.1.1 m,mem_initial (v.1.2.nodup v.1.1) (v.1.2.mem_iff.mp m)]
      have := same a m
      unfold U V at *
      omega
    exact iff_of_false (fun h => m (List.mem_of_mem_take h))
      (fun h => m (v.1.2.mem_iff.mpr (List.mem_of_mem_take h)))
  have len := eq.length_eq
  rw [List.length_take,List.length_take,Nat.min_eq_left u,Nat.min_eq_left w] at len
  change U s (Y s)+1 = V s (X s)+1 at len
  have full : (names s.1).length ≤ U s (Y s)+1 := by
    apply Nat.le_of_not_gt
    intro short
    exact v.2.2 _ (Nat.succ_pos _) (by simpa [names] using short) (len.symm ▸ eq)
  intro a ma
  have lt : U s a < (names s.1).length := List.idxOf_lt_length_of_mem ma
  have := same a ma
  omega

private theorem first_kept (v : Proper s) (pos : 0 < k) (l : List Nat) :
    X s ∈ (names (cut s l).1).take k := by
  rw [mem_initial (cut_valid v l).1 ((mem_cut ..).mpr ⟨x_mem v,List.mem_cons_self⟩)]
  change U (cut s l) (X s) < k
  rw [←cut_x v l]
  unfold U X
  cases names (cut s l).1 <;> simpa using pos

private theorem filtered_take (f : Nat → Bool) (l : List Nat) :
    (l.filter f).take ((l.take k).filter f).length = (l.take k).filter f := by
  have eq : l.filter f = (l.take k).filter f ++ (l.drop k).filter f := by
    rw [← List.filter_append,List.take_append_drop]
  rw [eq,List.take_left]

/-- Intersect a common prefix with the retained base. Nonemptiness
survives since the top head is retained. -/
theorem restrict_prefix (v : Proper s) (sub : r ⊆ l) (base : Irred (cut s r))
    (pos : 0 < k) (eq : ((names (cut s l).1).take k).Perm ((names (cut s l).2).take k)) :
    names (cut s r).1 ⊆ (names (cut s l).1).take k := by
  let f := keep s r
  have keep' (a : Nat) (m : a ∈ kept s r) : a ∈ kept s l := by
    simp only [kept,List.mem_cons] at m ⊢
    exact m.imp_right (fun t => t.imp_right (fun e => sub e))
  have twice (ns : List Nat) : (ns.filter (keep s l)).filter f = ns.filter f := by
    rw [List.filter_filter]
    apply List.filter_congr
    intro a _
    apply Bool.eq_iff_iff.mpr
    simp only [f,keep,Bool.and_eq_true,decide_eq_true_eq]
    exact ⟨fun h => h.1,fun h => ⟨h,keep' a h⟩⟩
  have u : (names (cut s l).1).filter f = names (cut s r).1 := by
    rw [names_cut_top,names_cut_top,twice]
  have w : (names (cut s l).2).filter f = names (cut s r).2 := by
    rw [names_cut_bot,names_cut_bot,twice]
  let m := (((names (cut s l).1).take k).filter f).length
  have hm : 0 < m := List.length_pos_iff.mpr (List.ne_nil_of_mem
    (List.mem_filter.mpr ⟨first_kept v pos l,show f (X s) = true by simp [f,keep,kept]⟩))
  have c := eq.filter f
  have pr : ((names (cut s r).1).take m).Perm ((names (cut s r).2).take m) := by
    unfold m
    rw [←u,←w,filtered_take,c.length_eq,filtered_take]
    exact c
  have all : (names (cut s r).1).length ≤ m := by
    simpa [names] using (Nat.le_of_not_gt (fun h => base m hm h pr))
  have full := List.take_of_length_le all
  rw [←u] at full
  unfold m at full
  rw [filtered_take,u] at full
  rw [←full]
  exact fun _ h => (List.mem_filter.mp h).1

/-- After restricting to the base, any remaining suffix can contain
only restored names. Each such name lies before an opposite head in
at least one row, so it cannot belong to that common suffix. -/
theorem restore_irred (v : Proper s) (sub : r ⊆ l) (base : Irred (cut s r))
    (inside : ∀ i ∈ l, i ∉ kept s r → Inside s i) : Irred (cut s l) := by
  intro k pos lt eq
  have all := restrict_prefix v sub base pos eq
  have d := cut_valid v l
  have len : k < (names (cut s l).1).length := by simpa [names] using lt
  let z := (names (cut s l).1)[k]
  have mz : Mem (cut s l) z := List.getElem_mem _
  have outside : z ∉ (names (cut s l).1).take k := by
    rw [mem_initial d.1 mz]
    simp [z,d.1.idxOf_getElem]
  obtain ⟨m,h⟩ := (mem_cut ..).mp mz
  have miss : z ∉ kept s r := fun e => outside (all ((mem_cut ..).mpr ⟨m,e⟩))
  have nx : z ≠ X s := fun e => miss (by simp [kept,e])
  have ny : z ≠ Y s := fun e => miss (by simp [kept,e])
  have ma := all ((mem_cut ..).mpr ⟨x_mem v,List.mem_cons_self⟩)
  have mb := all ((mem_cut ..).mpr ⟨y_mem v,List.mem_cons_of_mem _ List.mem_cons_self⟩)
  have hx : Mem (cut s l) (X s) := List.mem_of_mem_take ma
  have hy : Mem (cut s l) (Y s) := List.mem_of_mem_take mb
  apply (inside z (by simpa [kept,nx,ny] using h) miss).2
  refine ⟨⟨m,nx,ny⟩,fun before => outside ?_,fun before => outside (eq.mem_iff.mpr ?_)⟩
  · exact (mem_initial d.1 mz).mpr (Nat.lt_trans ((cut_u mz hy).mpr before)
      ((mem_initial d.1 hy).mp mb))
  · have nd := d.2.nodup d.1
    exact (mem_initial nd (d.2.mem_iff.mp mz)).mpr (Nat.lt_trans ((cut_v v mz hx).mpr before)
      ((mem_initial nd (d.2.mem_iff.mp hx)).mp (eq.mem_iff.mp ma)))

end Qwe.Rauzy.Select
