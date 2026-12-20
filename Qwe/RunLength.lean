import Qwe.ShuffleUnique

/-! A run with a fixed winning row can be shortened without changing
the labels, signs or gaps at either endpoint. For a positive winner
delete whole rotations. For a negative winner the prefix shrinks. -/
namespace Qwe.Rauzy

namespace RunLength
variable {s t : State} {a : Act} {as : List Act} {b : Bool}
    {x y : Cell} {w v u r : Row} {g : Signed.Row}

private def orient (b : Bool) (w v : Row) : State :=
  if b then (v,w) else (w,v)

private def same (b : Bool) (as : List Act) := ∀ a ∈ as, a.1 = b

private theorem bound (one : same b as) : runs as ≤ 1 := by
  induction as with
  | nil => exact Nat.zero_le _
  | cons a as ih =>
    cases as with
    | nil => exact Nat.le_refl _
    | cons c cs =>
      have eq := (one a List.mem_cons_self).trans
        (one c (List.mem_cons_of_mem _ List.mem_cons_self)).symm
      rw [runs,ite_eq_left eq,Nat.zero_add]
      exact ih fun i h => one i (List.mem_cons_of_mem _ h)

private theorem pop (p : Path (orient b w v) (a::as) t) (one : same b (a::as)) :
    ∃ q, Win w v q ∧ Path (orient b w q) as t ∧ same b as := by
  have e := one a List.mem_cons_self
  have tail : same b as := fun i h => one i (List.mem_cons_of_mem _ h)
  cases p with
  | cons h rest =>
    have turn := h.1
    rw [e] at turn
    cases b
    · cases turn with | top win _ => exact ⟨_,win,rest,tail⟩
    · cases turn with | bottom win _ => exact ⟨_,win,rest,tail⟩

private theorem fixed {q : Row}
    (p : Path (orient b (x::w) (y::v)) (a::as) t)
    (one : same b (a::as)) (nd : (names (y::v)).Nodup)
    (h : x.name ≠ y.name → Win (x::w) (y::v) q) :
    Path (orient b (x::w) q) as t ∧ same b as ∧ (names q).Nodup := by
  obtain ⟨r,win,rest,tail⟩ := pop p one
  have ne : x.name ≠ y.name := by cases win <;> assumption
  rw [Shuffle.win_same nd (h ne) win]
  exact ⟨rest,tail,win.order.nodup nd⟩

private theorem strip (d c : Row)
    (p : Path (orient b (x::w) ((d ++ c) ++ ⟨x.name,x.sign,g⟩::r)) as t)
    (one : same b as) (nd : (names ((d ++ c) ++ ⟨x.name,x.sign,g⟩::r)).Nodup)
    (le : d.length ≤ as.length) :
    ∃ bs, Path (orient b (x::w) ((c ++ d) ++ ⟨x.name,x.sign,g⟩::r)) bs t ∧
      same b bs ∧ bs.length + d.length = as.length := by
  induction d generalizing c as with
  | nil => exact ⟨as,by simpa using p,one,rfl⟩
  | cons y d ih =>
    cases as with
    | nil => simp at le
    | cons a as =>
      obtain ⟨p',one',nd'⟩ := fixed p one nd
        (fun ne => Win.pos (u := d ++ c) (v := r) (g := g) ne)
      obtain ⟨bs,path,h,len⟩ := ih (c ++ [y])
        (as := as) (by simpa [List.append_assoc] using p') one'
        (by simpa [List.append_assoc] using nd') (Nat.le_of_succ_le_succ le)
      exact ⟨bs,by simpa [List.append_assoc] using path,h,by simp [←len,Nat.add_assoc]⟩

private theorem consume (d : Row)
    (p : Path (orient b (x::w) (d ++ ⟨x.name,!x.sign,g⟩::r)) as t)
    (one : same b as) (nd : (names (d ++ ⟨x.name,!x.sign,g⟩::r)).Nodup) :
    as.length ≤ d.length := by
  induction d generalizing as r g with
  | nil =>
    cases as with
    | nil => exact Nat.le_refl _
    | cons a as =>
      obtain ⟨q,win,_⟩ := pop p one
      have ne : x.name ≠ x.name := by cases win <;> assumption
      exact False.elim (ne rfl)
  | cons y d ih =>
    cases as with
    | nil => exact Nat.zero_le _
    | cons a as =>
      obtain ⟨p',one',nd'⟩ := fixed p one nd
        (fun ne => Win.neg (u := d) (v := r) (g := g) ne)
      exact Nat.succ_le_succ (ih p' one' nd')

private theorem shorten {b : Bool} {as : List Act} {w v : Row} {t : State} (p : Path (orient b w v) as t)
    (one : same b as) (nd : (names v).Nodup) :
    ∃ bs, Path (orient b w v) bs t ∧ runs bs ≤ 1 ∧ bs.length ≤ v.length := by
  by_cases short : as.length ≤ v.length
  · exact ⟨as,p,bound one,short⟩
  cases as with
  | nil => exact False.elim (short (Nat.zero_le _))
  | cons a as =>
    obtain ⟨q,win,_⟩ := pop p one
    cases win with
    | @pos x y g w u r ne =>
      have le : (y::u).length ≤ (a::as).length := by
        simp only [List.length_cons,List.length_append] at short ⊢
        omega
      obtain ⟨bs,path,h,len⟩ := strip (x := x) (w := w) (g := g) (r := r)
        (y::u) [] (by simpa using p) one (by simpa using nd) le
      exact shorten (b := b) (w := x::w) (v := y::(u ++ ⟨x.name,x.sign,g⟩::r)) path h nd
    | @neg x y g w u r ne =>
      have le := consume (x := x) (w := w) (g := g) (r := r) (y::u) p one nd
      simp only [List.length_cons,List.length_append] at le short
      omega
termination_by as.length
decreasing_by simp_all only [List.length_cons]; omega

private theorem single (p : Path s as t) (one : same b as) (v : Valid s) :
    ∃ bs, Path s bs t ∧ runs bs ≤ 1 ∧ bs.length ≤ s.1.length := by
  cases b
  · rw [show s.1.length = s.2.length by simpa [names] using v.2.length_eq]
    exact shorten (b := false) (w := s.1) (v := s.2) p one (v.2.nodup v.1)
  · exact shorten (b := true) (w := s.2) (v := s.1) p one v.1

private theorem join {u : State} {bs cs : List Act} {k : Nat}
    (d : Path s bs u) (one : same b bs) (v : Valid s)
    (q : Path u cs t) (rc : runs cs ≤ k) (lc : cs.length ≤ k * u.1.length) :
    ∃ ds, Path s ds t ∧ runs ds ≤ k + 1 ∧ ds.length ≤ (k + 1) * s.1.length := by
  obtain ⟨es,p,r,l⟩ := single d one v
  refine ⟨_,p.append q,Nat.le_trans (runs_append_le ..) (by omega),?_⟩
  rw [List.length_append,Nat.succ_mul,d.length]
  rw [d.length] at l
  omega

/-- Keep the first run explicit so that a preceding move can join it. -/
private theorem first (p : Path s (a::as) t) (v : Valid s) :
    ∃ u bs cs k, Path s bs u ∧ same a.1 bs ∧ Path u cs t ∧
      runs cs ≤ k ∧ cs.length ≤ k * u.1.length ∧ k + 1 = runs (a::as) := by
  induction as generalizing a s with
  | nil =>
    cases p with
    | cons h q =>
      cases q
      exact ⟨_,[a],[],0,.cons h (.nil _),by simp [same],.nil _,Nat.le_refl _,Nat.zero_le _,rfl⟩
  | cons b as ih =>
    cases p with
    | @cons _ u _ _ _ h q =>
      obtain ⟨z,bs,cs,k,d,one,f,r,l,m⟩ := ih q (h.valid v)
      rw [runs,←m]
      split
      next eq =>
        rw [←eq] at one
        refine ⟨_,_,_,k,.cons h d,?_,f,r,l,by omega⟩
        intro i mem
        rcases List.mem_cons.mp mem with rfl|m
        · rfl
        · exact one i m
      next =>
        obtain ⟨ds,p',r',l'⟩ := join d one (h.valid v) f r l
        exact ⟨u,[a],ds,k+1,.cons h (.nil _),by simp [same],p',r',l',by omega⟩

end RunLength

variable {s t : State} {as : List Act} {k : Nat}

/-- Shortening whole runs preserves the exact endpoint. -/
theorem Path.run_length (p : Path s as t) (v : Valid s) :
    ∃ bs, Path s bs t ∧ runs bs ≤ runs as ∧ bs.length ≤ runs as * s.1.length := by
  cases as with
  | nil => exact ⟨[],p,Nat.le_refl _,Nat.zero_le _⟩
  | cons a as =>
    obtain ⟨_,_,_,_,d,one,f,r,l,m⟩ := RunLength.first p v
    rw [←m]
    exact RunLength.join d one v f r l

/-- A cost certificate yields a path of at most one row length per run. -/
theorem Cost.run_length (c : Cost k s t) (v : Valid s) :
    ∃ bs u, Path s bs u ∧ Equivalent u t ∧ runs bs ≤ k ∧ bs.length ≤ k * s.1.length := by
  obtain ⟨_,_,p,e,h⟩ := c
  obtain ⟨_,d,r,l⟩ := p.run_length v
  exact ⟨_,_,d,e,Nat.le_trans r h,Nat.le_trans l (Nat.mul_le_mul_right _ h)⟩

end Qwe.Rauzy
