import Qwe.PositiveChecks

/-! The finite test lifts through arbitrary positive blocks.
No move on the large pair is counted more than once per lifted run. -/
namespace Qwe.Rauzy.Plain
variable {x y k p q i j : Nat} {u v w z a b c d r s t : Row}

def expandBy (f : Nat → Nat) (g : Nat → Row) (a : Row) :=
  a.flatMap fun i => f i :: g i

theorem Check.path (f : Nat → Nat) (g h : Nat → Row) (p q : Nat) (pre : Row)
    (yes : Check.play x k i a b = true) :
    ∃ c d, Walk (4*k) (p::(expandBy f g a ++ [q])) (q::(pre ++ expandBy f h b ++ [p]))
      (p::f x::(c ++ [q])) (q::(d ++ [p])) := by
  have stop (a b : Row) (k : Nat) (e : a.head? = some x) :
      ∃ c d, Walk (4*k) (p::(expandBy f g a ++ [q])) (q::(pre ++ expandBy f h b ++ [p]))
        (p::f x::(c ++ [q])) (q::(d ++ [p])) := by
    obtain ⟨r,rfl⟩ := List.head?_eq_some_iff.mp e
    exact ⟨g x ++ expandBy f g r,pre ++ expandBy f h b,by simp [expandBy]; exact .stay⟩
  induction k generalizing a b i with
  | zero => exact stop a b 0 (beq_iff_eq.mp yes)
  | succ k ih =>
    rw [play] at yes
    split at yes
    · exact stop a b _ (beq_iff_eq.mp yes)
    split at yes
    next u v hu hv =>
      obtain ⟨l,m,t,rfl,rfl⟩ := jump_ok hu
      obtain ⟨r,s,w,rfl,rfl⟩ := jump_ok hv
      obtain ⟨c,d,go⟩ := ih yes
      let x := i%8
      let y := (i/8)%8
      have one := switch p q (f x) (f y)
        (expandBy f g l) (g x ++ expandBy f g m) (g y ++ expandBy f g t)
        (pre ++ expandBy f h r) (h x ++ expandBy f h s) (h y ++ expandBy f h w)
      refine ⟨c,d,?_⟩
      rw [Nat.mul_succ,Nat.add_comm]
      simp only [expandBy,List.flatMap_append,List.flatMap_cons,List.append_assoc,
        List.cons_append,x,y] at one go ⊢
      exact one.join go
    next => contradiction

theorem flat_eq {f g : Nat → Row} (a : Row) (eq : ∀ i ∈ a, f i = g i) :
    a.flatMap f = a.flatMap g := by
  induction a with
  | nil => rfl
  | cons x a ih =>
    rw [List.flatMap_cons,List.flatMap_cons,eq _ List.mem_cons_self,ih (fun i m => eq i (List.mem_cons_of_mem _ m))]

private theorem block_table (a : Row) (keep : Nat → Bool) (nd : a.Nodup) :
    ∃ pre f, a = pre ++ expandBy id f (a.filter keep) ∧ ∀ i ∈ pre, keep i = false := by
  induction a with
  | nil => exact ⟨[],fun _ => [],rfl,by simp⟩
  | cons x a ih =>
    obtain ⟨miss,nd⟩ := List.nodup_cons.mp nd
    obtain ⟨pre,f,eq,n⟩ := ih nd
    by_cases e : keep x = true
    · let f' := fun i => if i = x then pre else f i
      have same : expandBy id f' (a.filter keep) = expandBy id f (a.filter keep) := by
        unfold expandBy; apply flat_eq
        intro i m
        have ne : i ≠ x := fun h => miss (h ▸ (List.mem_filter.mp m).1)
        simp [f',ne]
      refine ⟨[],f',?_,by simp⟩
      rw [List.filter_cons_of_pos e,List.nil_append]
      unfold expandBy at same ⊢
      rw [List.flatMap_cons,same]; simpa [f',expandBy] using eq
    · exact ⟨x::pre,f,by simp [e]; exact eq,by simp [e]; exact n⟩

theorem table_first (keep : Nat → Bool) (nd : (y::a).Nodup) (yes : keep y = true) :
    ∃ f, y::a = expandBy id f ((y::a).filter keep) := by
  obtain ⟨pre,f,eq,n⟩ := block_table _ keep nd
  cases pre with
  | nil => exact ⟨f,eq⟩
  | cons i pre =>
    have hit := (List.cons.inj eq).1
    rw [hit,n i List.mem_cons_self] at yes
    contradiction

theorem compress_first {a b : Row} (h : Basic (y::a) b) (keep : Nat → Bool) (yes : keep y = true)
    (pattern : Pattern.Six ((y::a).filter keep) (b.filter keep))
    (solver : ∀ {a b : Row}, Basic a b → Pattern.Six a b → a.length ≤ 7 →
      a.head? = some y → x ∈ a → after x b ≠ some y →
      ∀ (p q : Nat) (g h : Nat → Row) (pre : Row), ∃ c d,
        Walk 16 (p::(expandBy id g a ++ [q])) (q::(pre ++ expandBy id h b ++ [p]))
          (p::x::(c ++ [q])) (q::(d ++ [p])))
    (size : ((y::a).filter keep).length ≤ 7)
    (target : x ∈ (y::a).filter keep) (free : after x (b.filter keep) ≠ some y) (p q : Nat) :
    ∃ c d, Walk 16 (p::((y::a) ++ [q])) (q::(b ++ [p])) (p::x::(c ++ [q])) (q::(d ++ [p])) := by
  obtain ⟨g,top⟩ := table_first keep h.nodup yes
  obtain ⟨pre,j,bot,_⟩ := block_table b keep h.flip.nodup
  have ok := solver ⟨h.nodup.filter _,h.perm.filter _⟩ pattern size
    (by simp [yes]) target free p q g j pre
  rw [←top,←bot] at ok
  exact ok

end Qwe.Rauzy.Plain
