import Qwe.PositiveComplete

/-! Propagate the sixth-degree estimate through the projection onto
positive blocks. The last statement weakens it to degree nine for
the representative argument. -/
namespace Qwe.Rauzy
namespace Plain
variable {x y k : Nat} {u v w z a b c d s t : Row}

private theorem cut_shift (r : Shift x ((y::u) ++ s) v)
    (nd : ((y::u) ++ s).Nodup) (m : x ∈ y::u) :
    ∃ c, Shift x (y::u) c ∧ v = c ++ s := by
  have form : ∃ a c, u ++ s = a ++ x::c ∧ x ≠ y ∧ v = a ++ y::x::c := by
    generalize e : (y::u) ++ s = l at r
    cases r with
    | @take j a c h =>
      simp only [List.cons_append,List.cons.injEq] at e
      exact ⟨a,c,e.2,by rw [e.1]; exact h,by rw [e.1]⟩
  obtain ⟨a,c,e,ne,rfl⟩ := form
  have mx := (List.mem_cons.mp m).resolve_left ne
  have n : (u ++ s).Nodup := (List.nodup_cons.mp nd).2
  rw [e] at n
  have xa : x ∉ a := fun h => (List.nodup_append.mp n).2.2 _ h _ List.mem_cons_self rfl
  rcases List.append_eq_append_iff.mp e with ⟨l,rfl,_⟩|⟨l,rfl,h⟩
  · exact False.elim (xa (List.mem_append_left _ mx))
  · cases l with
    | nil => exact False.elim (xa (by simpa using mx))
    | cons i t =>
      simp only [List.cons_append,List.cons.injEq] at h
      obtain ⟨rfl,rfl⟩ := h
      exact ⟨_,.take ne,by simp⟩

private theorem Slides.firstPart (r : Slides k (u ++ s) (v ++ t) w z)
    (nd : (u ++ s).Nodup) (pr : (u ++ s).Perm (v ++ t)) (pos : u ≠ []) (perm : u.Perm v) :
    ∃ i j, Slides k u v i j ∧ w = i ++ s ∧ z = j ++ t := by
  induction k generalizing u v with
  | zero =>
    cases r
    exact ⟨_,_,.nil _ _,rfl,rfl⟩
  | succ k ih =>
    obtain ⟨x,u,rfl⟩ := List.exists_cons_of_ne_nil pos
    obtain ⟨y,v,rfl⟩ := List.exists_cons_of_ne_nil
      (show v ≠ [] by intro eq; subst v; cases perm.eq_nil)
    cases r with
    | top one rest =>
      obtain ⟨c,h,rfl⟩ := cut_shift (s := t) (u := v) (y := y)
        one (pr.nodup nd) (perm.mem_iff.mp (List.mem_cons_self ..))
      obtain ⟨i,j,r,e,f⟩ := ih (u := x::u) (v := c) rest nd
        (pr.trans one.perm) pos (perm.trans h.perm)
      exact ⟨i,j,.top h r,e,f⟩
    | bottom one rest =>
      obtain ⟨c,h,rfl⟩ := cut_shift (s := s) (u := u) (y := x)
        one nd (perm.mem_iff.mpr (List.mem_cons_self ..))
      have pc := h.perm.symm.trans perm
      have ne : c ≠ [] := by intro e; subst c; cases pc.nil_eq
      obtain ⟨i,j,r,e,f⟩ := ih (u := c) (v := y::v) rest
        (one.perm.nodup nd) (one.perm.symm.trans pr) ne pc
      exact ⟨i,j,.bottom h r,e,f⟩


private theorem min_length {k : Nat} (r : Slides (k+1) u v w z) (p : u.Perm v) :
    2 ≤ u.length := by
  cases r with
  | top a _ =>
    cases a
    rw [p.length_eq]
    simp
    omega
  | bottom a _ =>
    cases a
    simp
    omega

namespace Slides

/-- Restrict to a shortest common prefix, shorten there, and reattach
the untouched suffixes. This also covers reducible projections. -/
theorem six (r : Slides k u v w z)
    (nd : u.Nodup) (perm : u.Perm v) :
    ∃ j ≤ 629 * u.length ^ 6, Slides j u v w z := by
  generalize hn : u.length = n
  induction n using Nat.strongRecOn generalizing u v w z with
  | ind n ih =>
    by_cases basic : NoSplit u v
    · cases k with
      | zero => exact ⟨0,Nat.zero_le _,r⟩
      | succ k =>
        obtain ⟨j,h,p⟩ := equal_six ⟨nd,perm⟩ basic (min_length r perm) (r.forward nd perm)
        rw [← hn]; exact ⟨j,h,backward p nd perm⟩
    · simp only [NoSplit,Classical.not_forall] at basic
      obtain ⟨a,b,c,d,rfl,rfl,pr,nz,nc⟩ := basic
      obtain ⟨i,q,path,rfl,rfl⟩ := r.firstPart nd perm nz pr
      have ht : a.length < (a ++ c).length := by
        rw [List.length_append]
        have := List.length_pos_iff.mpr nc
        omega
      obtain ⟨j,cost,short⟩ := ih a.length (by omega) path (List.nodup_append.mp nd).1 pr rfl
      rw [← hn]
      exact ⟨j,Nat.le_trans cost (Nat.mul_le_mul_left _
        (Nat.pow_le_pow_left (Nat.le_of_lt ht) _)), short.append c d⟩

end Slides
end Plain

namespace Plus
variable {u v w z : Row} {ds : List Bool} {act : Nat → Bool}

theorem checkpoint_six (r : Trace u v ds w z)
    (ok : Valid (u,v)) (pal : Palette act u v)
    (i : Ready act u) (j : Ready act v) (l : Ready act w) (m : Ready act z) :
    ExactCost (629 * u.length^6) (u,v) (w,z) := by
  obtain ⟨f,a,top⟩ := table_exists ok.1 i
  obtain ⟨g,c,bot⟩ := table_exists (ok.2.nodup ok.1) j
  have nd : ((names u).filter act).Nodup := List.Pairwise.filter _ ok.1
  have perm : ((names u).filter act).Perm ((names v).filter act) := ok.2.filter act
  have hlen : ((names u).filter act).length ≤ u.length := by
    simpa only [names,List.length_map] using List.length_filter_le act (names u)
  have cap : 629 * ((names u).filter act).length^6 ≤ 629 * u.length^6 :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hlen _)
  generalize (names u).filter act = ii at a top nd perm cap
  generalize (names v).filter act = jj at c bot perm
  dsimp only at a c
  rw [a,c] at r ok pal
  obtain ⟨k,s,t,proj,e,d⟩ := project top bot perm pal ok.1 (ok.2.nodup ok.1) l m r
  obtain ⟨n,small,short⟩ := proj.six nd perm
  have lifted := lift short top bot pal ok
  exact (show ExactCost n (u,v) (w,z) by rw [a,c,e,d]; exact lifted).mono (Nat.le_trans small cap)

theorem six (r : Trace u v ds w z)
    (ok : Valid (u,v)) : ExactCost (629 * u.length^6 + 2) (u,v) (w,z) := by
  have pal := palette ok
  rcases r.initial pal with solid | ⟨i,j,a,b,p,q,ri,rj,h⟩
  · exact (r.single ok solid).mono (by omega)
  have pal' := pal.perm p.perm.1 p.perm.2
  obtain ⟨l,m,c,d,s,t,rl,rm,g⟩ := q.final pal' ri rj
  have mid := checkpoint_six s (p.valid ok) pal' ri rj rl rm
  have last := t.single (s.valid (p.valid ok)) g
  rw [p.perm.1.length_eq]
  exact ((p.single ok h).trans (mid.trans last)).mono (by omega)


end Plus

theorem onlyS_six {s t : State} {as : List Act} (v : Valid s) (p : Path s as t) (o : OnlyS as) :
    Plus.ExactCost (629 * s.1.length^6 + 2) s t :=
  Plus.six (Plus.trace_of_path p v o) v

theorem nine : ∃ C, ∀ {s t : State} {as : List Act}, Valid s → Distinct s → Irred t →
    Path s as t → OnlyS as → Cost (C * s.1.length ^ 9) s t := by
  refine ⟨631,?_⟩
  intro s t as v d _ p o
  apply (onlyS_six v p o).cost.mono
  obtain ⟨x,y,u,w,eq,_⟩ := d
  change names s.1 = x::u at eq
  have pos : 0 < s.1.length := by
    have l := congrArg List.length eq
    simp [names] at l; omega
  have := Nat.pow_le_pow_right pos (show 6 ≤ 9 by decide)
  have := Nat.pow_pos (n := 9) pos
  omega

end Qwe.Rauzy
