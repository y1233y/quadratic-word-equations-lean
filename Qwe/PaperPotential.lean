import Qwe.PotentialPrefix
import Qwe.SelectOrder

/-!
§5.4. The potential from the inversion graph. In either order the
last vertex of each component represents that component exactly once.
We show that its position is a common prefix length, and conversely.
-/
namespace Qwe.Signed.Blocks
open scoped Classical
variable {u v r t : List Nat} {x y z k : Nat}

/-- Edges record opposite relative orders, ignoring the signs. -/
def Edge (u v : List Nat) (x y : Nat) :=
  (u.idxOf x < u.idxOf y ∧ v.idxOf y < v.idxOf x) ∨
  (u.idxOf y < u.idxOf x ∧ v.idxOf x < v.idxOf y)

inductive Joined (u v : List Nat) : Nat → Nat → Prop where
  | refl {x : Nat} (m : x ∈ u) : Joined u v x x
  | step {x y z : Nat} (p : Joined u v x y) (e : Edge u v y z) (m : z ∈ u) : Joined u v x z

theorem Joined.ends (p : Joined u v x y) : x ∈ u ∧ y ∈ u := by
  induction p with
  | refl h => exact ⟨h,h⟩
  | step _ _ m ih => exact ⟨ih.1,m⟩

theorem Joined.trans (p : Joined u v x y) (q : Joined u v y z) : Joined u v x z := by
  induction q with
  | refl => exact p
  | step _ e m ih => exact .step ih e m

theorem Joined.symm (p : Joined u v x y) : Joined u v y x := by
  induction p with
  | refl m => exact .refl m
  | step p e m ih => exact (Joined.step (.refl m) (Or.symm e) p.ends.2).trans ih

private theorem idx_eq {l : List Nat} (a : x ∈ l) (b : y ∈ l)
    (eq : l.idxOf x = l.idxOf y) : x = y := by
  have hx := List.getElem_idxOf (List.idxOf_lt_length_of_mem a)
  have hy := List.getElem_idxOf (List.idxOf_lt_length_of_mem b)
  rw [← hx,← hy]
  simp only [eq]

/-- A vertex between the endpoints of an inversion belongs to the
same component. This applies with the two rows interchanged as well. -/
private theorem between (a : x ∈ u) (b : y ∈ u) (c : z ∈ u)
    (e : Edge u v x y) (l : u.idxOf x ≤ u.idxOf z) (h : u.idxOf z ≤ u.idxOf y) :
    Joined u v x z := by
  by_cases xz : u.idxOf x = u.idxOf z
  · exact (idx_eq a c xz) ▸ Joined.refl a
  by_cases yz : u.idxOf y = u.idxOf z
  · rw [← idx_eq b c yz]
    exact .step (.refl a) e b
  have rev : v.idxOf y < v.idxOf x := by unfold Edge at e; omega
  by_cases lt : v.idxOf z < v.idxOf x
  · exact .step (.refl a) (.inl ⟨by omega,lt⟩) c
  · exact .step (.step (.refl a) e b) (.inr ⟨by omega,by omega⟩) c

theorem contiguous (p : Joined u v x y) (m : z ∈ u)
    (l : u.idxOf x ≤ u.idxOf z) (h : u.idxOf z ≤ u.idxOf y) :
    Joined u v x z := by
  induction p with
  | refl a =>
    have eq := idx_eq a m (by omega)
    rw [← eq]
    exact .refl a
  | @step i j path e b ih =>
    by_cases hi : u.idxOf z ≤ u.idxOf i
    · exact ih hi
    · exact path.trans (between path.ends.2 b m e (by omega) h)

theorem Joined.swap (p : u.Perm v) (j : Joined u v x y) : Joined v u x y := by
  induction j with
  | refl a => exact .refl (p.mem_iff.mp a)
  | step _ e a ih =>
    exact .step ih (e.elim (fun l => .inr l.symm) (fun r => .inl r.symm)) (p.mem_iff.mp a)

theorem contiguous_both (p : u.Perm v) (j : Joined u v x y) (m : z ∈ u)
    (mid : (u.idxOf x ≤ u.idxOf z ∧ u.idxOf z ≤ u.idxOf y) ∨
      (v.idxOf x ≤ v.idxOf z ∧ v.idxOf z ≤ v.idxOf y)) : Joined u v x z := by
  rcases mid with ⟨a,b⟩|⟨a,b⟩
  · exact contiguous j m a b
  · exact (contiguous (j.swap p) (p.mem_iff.mp m) a b).swap p.symm

theorem same_order (p : u.Perm v) (a : x ∈ u) (b : y ∈ u) (d : ¬Joined u v x y) :
    u.idxOf x < u.idxOf y ↔ v.idxOf x < v.idxOf y := by
  have ne : x ≠ y := by rintro rfl; exact d (.refl a)
  have diff : u.idxOf x ≠ u.idxOf y := fun h => ne (idx_eq a b h)
  have diff' : v.idxOf x ≠ v.idxOf y :=
    fun h => ne (idx_eq (p.mem_iff.mp a) (p.mem_iff.mp b) h)
  have no : ¬Edge u v x y := fun e => d (.step (.refl a) e b)
  unfold Edge at no
  omega

def Last (u v : List Nat) (x : Nat) : Prop :=
  ∀ y, Joined u v x y → u.idxOf y ≤ u.idxOf x

/-- Exactly one vertex in the component containing x is its last
vertex in the top order. -/
theorem representative {x : Nat} (m : x ∈ u) :
    ∃ y, Joined u v x y ∧ Last u v y ∧ ∀ z, Joined u v x z → Last u v z → z = y := by
  by_cases h : Last u v x
  · refine ⟨x,.refl m,h,fun z p l => idx_eq p.ends.2 m ?_⟩
    exact Nat.le_antisymm (h z p) (l x p.symm)
  unfold Last at h
  simp only [Classical.not_forall] at h
  obtain ⟨y,p,lt⟩ := h
  obtain ⟨z,q,l,uniq⟩ := representative p.ends.2
  exact ⟨z,p.trans q,l,fun i r => uniq i (p.symm.trans r)⟩
termination_by u.length - u.idxOf x
decreasing_by have := List.idxOf_lt_length_of_mem p.ends.2; omega

private theorem initial (nd : u.Nodup) (m : x ∈ u) :
    x ∈ u.take k ↔ u.idxOf x < k := by
  rw [List.mem_take_iff_getElem]
  constructor
  · rintro ⟨j,h,rfl⟩
    rw [nd.idxOf_getElem]
    omega
  · intro p
    have lt := List.idxOf_lt_length_of_mem m
    exact ⟨_,by omega,List.getElem_idxOf lt⟩

/-- No inversion crosses a common prefix boundary. -/
theorem closed (nd : u.Nodup) (p : u.Perm v) (c : Common u v k)
    (j : Joined u v x y) (lt : u.idxOf x < k) : u.idxOf y < k := by
  have both (i : Nat) (m : i ∈ u) : u.idxOf i < k ↔ v.idxOf i < k :=
    (initial nd m).symm.trans ((List.Perm.mem_iff c).trans (initial (p.nodup nd) (p.mem_iff.mp m)))
  induction j with
  | refl _ => exact lt
  | @step i y q e m ih =>
    have left := ih
    have right := (both i q.ends.2).mp left
    have same := both y m
    unfold Edge at e
    omega

/-- A union of initial components is a prefix in both orders.
A missing member would have k other members preceding it inside a set of size k. -/
theorem initial_union (nd : u.Nodup) (p : u.Perm v)
    (whole : ∀ x ∈ u, ∀ y ∈ u, u.idxOf x < k → k ≤ u.idxOf y → ¬Joined u v x y) :
    Common u v k := by
  have order (x) (mx : x ∈ u) (y) (my : y ∈ u)
      (l : u.idxOf x < k) (r : k ≤ u.idxOf y) : v.idxOf x < v.idxOf y :=
    (same_order p mx my (whole x mx y my l r)).mp (by omega)
  have sub : u.take k ⊆ v.take k := by
    intro x hx
    have mx := List.mem_of_mem_take hx
    apply Classical.byContradiction
    intro miss
    have uniq := List.nodup_cons.mpr (show x ∉ v.take k ∧ (v.take k).Nodup from
      ⟨miss,(p.nodup nd).take⟩)
    have more := uniq.length_le_of_subset (l₂ := u.take k) (by
      intro y hy
      rcases List.mem_cons.mp hy with e | b
      · exact e.symm ▸ hx
      have my := p.mem_iff.mpr (List.mem_of_mem_take b)
      rw [initial nd my]
      apply Classical.byContradiction
      intro far
      have before := order x mx y my ((initial nd mx).mp hx) (by omega)
      exact miss ((initial (p.nodup nd) (p.mem_iff.mp mx)).mpr
        (Nat.lt_trans before ((initial (p.nodup nd) (p.mem_iff.mp my)).mp b))))
    simp [p.length_eq] at more; omega
  apply (List.perm_ext_iff_of_nodup (nd.take) (p.nodup nd).take).mpr
  intro z
  refine ⟨fun m => sub m, fun m => ?_⟩
  apply Classical.byContradiction
  intro bad
  have unique : (z :: u.take k).Nodup := List.nodup_cons.mpr ⟨bad,nd.take⟩
  have more := unique.length_le_of_subset (l₂ := v.take k)
    (fun _ hat => (List.mem_cons.mp hat).elim (fun eq => eq.symm ▸ m) (fun e => sub e))
  simp [p.length_eq] at more; omega

theorem last_iff (nd : u.Nodup) (p : u.Perm v) (m : z ∈ u) :
    Last u v z ↔ Common u v (u.idxOf z + 1) := by
  constructor
  · intro last
    apply initial_union nd p
    intro x _ y _ lx ly xy
    have xz := contiguous_both p xy m (.inl ⟨by omega,by omega⟩)
    have := last _ (xz.symm.trans xy)
    omega
  · intro h y j
    exact Nat.le_of_lt_succ (closed nd p h j (Nat.lt_succ_self _))

noncomputable def components (u v : List Nat) :=
  u.countP fun x => decide (Last u v x)

private theorem indices (nd : u.Nodup) :
    u.map (fun x => u.idxOf x + 1) = List.range' 1 u.length := by
  apply List.ext_getElem
  · simp
  · intro i hi _
    simp [nd.idxOf_getElem,Nat.add_comm]

theorem count_boundaries (nd : u.Nodup) (p : u.Perm v) :
    components u v = (List.range' 1 u.length).countP (fun k => !missing u v k) := by
  rw [← indices nd,List.countP_map,components]
  apply List.countP_congr
  intro z m
  simpa [missing,Common] using last_iff nd p m

theorem potential_eq (nd : u.Nodup) (p : u.Perm v) :
    prefixPotential u v + components u v = u.length := by
  rw [count_boundaries nd p,prefixPotential]
  simpa using (List.length_eq_countP_add_countP (l := List.range' 1 u.length) (missing u v)).symm


private theorem count_mono {f g : Nat → Bool} {l : List Nat}
    (sub : ∀ x ∈ l, f x = true → g x = true) :
    l.countP f ≤ l.countP g := by
  induction l with
  | nil => exact Nat.le_refl _
  | cons x l ih =>
    have tail := ih (fun y m => sub _ (List.mem_cons_of_mem _ m))
    have head := sub x (List.mem_cons_self ..)
    rw [List.countP_cons,List.countP_cons]
    split <;> split <;> first | omega | contradiction | solve_by_elim

/-- Deletion preserves every edge of the surviving induced subgraph. -/
theorem Joined.restrict {f : Nat → Bool} (q : Joined (u.filter f) (v.filter f) x y) :
    Joined u v x y := by
  induction q with
  | refl a => exact .refl (List.mem_filter.mp a).1
  | step p e m ih =>
    have a := (List.mem_filter.mp p.ends.2).2
    obtain ⟨b,c⟩ := List.mem_filter.mp m
    unfold Edge at e
    simp only [Rauzy.Select.filter_lt a c,Rauzy.Select.filter_lt c a] at e
    exact .step ih e b

/-- A surviving last vertex is still last in its component. Each deleted
vertex therefore accounts for the loss of at most one component. -/
theorem deletion (f : Nat → Bool) (u v : List Nat) :
    components u v + (u.filter f).length ≤
      components (u.filter f) (v.filter f) + u.length := by
  let endOld x := decide (Last u v x)
  let endNew x := decide (Last (u.filter f) (v.filter f) x)
  have end_kept : (u.filter f).countP endOld ≤ (u.filter f).countP endNew := by
    apply count_mono
    intro x m h
    have last : Last u v x := of_decide_eq_true h
    apply decide_eq_true
    intro y p
    have xk := (List.mem_filter.mp m).2
    have yk := (List.mem_filter.mp p.ends.2).2
    exact Nat.le_of_not_gt (fun lt => Nat.not_lt_of_ge (last _ p.restrict)
      ((Rauzy.Select.filter_lt xk yk _).mp lt))
  have loss : u.countP endOld + (u.filter f).length ≤
      (u.filter f).countP endOld + u.length := by
    generalize u = l
    induction l with
    | nil => exact Nat.le_refl _
    | cons z l ih =>
      cases h : f z <;> simp only [List.filter_cons,h,Bool.false_eq_true,↓reduceIte,
        List.countP_cons,List.length_cons] <;> split <;> omega
  change u.countP endOld + _ ≤ (u.filter f).countP endNew + _
  exact Nat.le_trans loss (Nat.add_le_add_right end_kept _)

theorem potential_filter (nd : u.Nodup) (p : u.Perm v) (f : Nat → Bool) :
    prefixPotential (u.filter f) (v.filter f) ≤ prefixPotential u v := by
  have a := potential_eq nd p
  have b := potential_eq (nd.sublist List.filter_sublist) (p.filter f)
  have d := deletion f u v
  omega

private theorem prefix_kept (keep : ∀ i, Common u v i → Common r t i) (i : Nat) :
    (!missing u v i) = true → (!missing r t i) = true := by
  simpa [Common,missing] using keep i

theorem potential_mono (nd : u.Nodup) (p : u.Perm v) (nd' : r.Nodup)
    (p' : r.Perm t) (len : u.length = r.length) (keep : ∀ i, Common u v i → Common r t i) :
    prefixPotential r t ≤ prefixPotential u v := by
  have more : components u v ≤ components r t := by
    rw [count_boundaries nd p,count_boundaries nd' p',←len]
    exact count_mono (fun i _ => prefix_kept keep i)
  have a := potential_eq nd p
  have b := potential_eq nd' p'
  omega

/-- At fixed length, a new common prefix gives one extra boundary.
No component boundary is lost. -/
theorem increase (nd : u.Nodup) (p : u.Perm v) (nd' : r.Nodup) (p' : r.Perm t)
    (len : u.length = r.length) (keep : ∀ i, Common u v i → Common r t i)
    (le : k ≤ u.length) (old : ¬Common u v k) (new : Common r t k) :
    components u v < components r t := by
  rw [count_boundaries nd p,count_boundaries nd' p',←len]
  have pos : k ≠ 0 := by rintro rfl; exact old .rfl
  have mem : k ∈ List.range' 1 u.length := List.mem_range'_1.mpr (by omega)
  obtain ⟨a,b,e⟩ := List.mem_iff_append.mp mem
  have h (l : List Nat) : l.countP (fun i => !missing u v i) ≤
      l.countP (fun i => !missing r t i) := count_mono (fun i _ => prefix_kept keep i)
  have x := h a
  have y := h b
  have no : missing u v k = true := decide_eq_true old
  have yes : missing r t k = false := decide_eq_false (fun h => h new)
  simp only [e,List.countP_append,List.countP_cons,no,yes,Bool.not_false,Bool.not_true,
    Bool.false_eq_true,↓reduceIte]
  omega

theorem potential_strict (nd : u.Nodup) (p : u.Perm v) (nd' : r.Nodup) (p' : r.Perm t)
    (len : u.length = r.length) (keep : ∀ i, Common u v i → Common r t i)
    (le : k ≤ u.length) (old : ¬Common u v k) (new : Common r t k) :
    prefixPotential r t < prefixPotential u v := by
  have more := increase nd p nd' p' len keep le old new
  have a := potential_eq nd p
  have b := potential_eq nd' p'
  omega

end Qwe.Signed.Blocks
