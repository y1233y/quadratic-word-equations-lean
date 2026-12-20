import Qwe.PositiveCore

/-! Consecutive rotations of the same row combine into one rotation.
We use this to express any walk by alternating, proper rotations. -/
namespace Qwe.Rauzy.Plain
variable {x y k p q i j : Nat} {u v w z a b c d r s t : Row}

def Rot (a b : Row) : Prop := ∃ c d, a = c ++ d ∧ b = d ++ c

theorem Rot.refl (a : Row) : Rot a a := ⟨[],a,rfl,by simp⟩

theorem Rot.trans (l : Rot u v) (r : Rot v w) : Rot u w := by
  obtain ⟨a,b,rfl,rfl⟩ := l
  obtain ⟨c,d,eq,rfl⟩ := r
  rcases List.append_eq_append_iff.mp eq with ⟨e,rfl,rfl⟩ | ⟨e,rfl,rfl⟩
  · exact ⟨e,d ++ b,by simp,by simp⟩
  · exact ⟨a ++ c,e,by simp,by simp⟩

theorem Rot.reverse (l : Rot u v) : Rot u.reverse v.reverse := by
  obtain ⟨a,b,rfl,rfl⟩ := l
  exact ⟨_,_,List.reverse_append,List.reverse_append⟩

theorem Rot.mirror (l : Rot (x::u) (y::v)) : Rot (x::u.reverse) (y::v.reverse) :=
  (show Rot (x::u.reverse) (x::u).reverse from ⟨[x],_,rfl,by simp⟩).trans
    (l.reverse.trans ⟨v.reverse,[y],by simp,rfl⟩)

inductive Alt : Nat → Row → Row → Row → Row → Prop where
  | done {u v : Row} : Alt 0 u v u v
  | go {n x : Nat} {t a b c w z : Row} (left : a ≠ []) (right : b ≠ [])
    (more : Alt n (b ++ a ++ x::c) (x::t) z w) :
    Alt (n+1) (x::t) (a ++ b ++ x::c) w z

def Normal (k : Nat) (u v w z : Row) :=
  ∃ i ≤ k, Alt i u v w z ∨ Alt i v u z w

theorem Alt.walk (p : Alt k u v w z) : Walk k u v w z := by
  induction p with
  | done => exact .stay
  | go _ _ _ ih => exact ((Walk.top ..).join ih.flip).mono (by omega)

private theorem unique_split (nd : (a ++ x::c).Nodup)
    (eq : a ++ x::c = b ++ x::d) : a = b ∧ c = d := by
  have nf : x ∉ a := fun h => (List.nodup_append.mp nd).2.2 _ h _ List.mem_cons_self rfl
  rw [eq] at nd
  have ns : x ∉ b := fun h => (List.nodup_append.mp nd).2.2 _ h _ List.mem_cons_self rfl
  rcases List.append_eq_append_iff.mp eq with ⟨e,rfl,ec⟩ | ⟨e,rfl,ec⟩
  · cases e with
    | nil => simp_all
    | cons y t =>
      have := (List.cons.inj ec).1
      exact False.elim (ns (by simp [this]))
  · cases e with
    | nil => simp_all
    | cons y t =>
      have := (List.cons.inj ec).1
      exact False.elim (nf (by simp [this]))

theorem Alt.peel (p : Alt (k+1) (x::t) (a ++ x::c) w z) (nd : (a ++ x::c).Nodup) :
    ∃ l r, a = l ++ r ∧ l ≠ [] ∧ r ≠ [] ∧ Alt k (r ++ l ++ x::c) (x::t) z w := by
  generalize e : a ++ x::c = v at p
  cases p with
  | go h j q =>
    obtain ⟨rfl,rfl⟩ := unique_split nd e
    exact ⟨_,_,rfl,h,j,q⟩

theorem Alt.opening (p : Alt k (x::t) (a ++ x::c) w z) (nd : (a ++ x::c).Nodup)
    (ne : w ≠ x::t ∨ z ≠ a ++ x::c) :
    ∃ i l r, k = i+1 ∧ a = l ++ r ∧ l ≠ [] ∧ r ≠ [] ∧ Alt i (r ++ l ++ x::c) (x::t) z w := by
  cases k with
  | zero => cases p; simp at ne
  | succ n =>
    obtain ⟨l,r,h,j,o,q⟩ := p.peel nd
    exact ⟨n,l,r,rfl,h,j,o,q⟩

theorem Normal.flip (p : Normal k u v w z) : Normal k v u z w := by
  obtain ⟨i,l,a⟩ := p; exact ⟨i,l,a.symm⟩

theorem Normal.mono (p : Normal i u v w z) (h : i ≤ j) : Normal j u v w z := by
  obtain ⟨n,l,a⟩ := p; exact ⟨n,Nat.le_trans l h,a⟩

private theorem start (e : Rot a b) (p : Alt i (b ++ x::c) (x::t) z w) :
    Normal (i+1) (x::t) (a ++ x::c) w z := by
  obtain ⟨l,r,rfl,rfl⟩ := e
  by_cases hl : l = []
  · subst l; simp at p ⊢; exact ⟨i,by omega,.inr p⟩
  by_cases hr : r = []
  · subst r; simp at p ⊢; exact ⟨i,by omega,.inr p⟩
  exact ⟨_,Nat.le_refl _,.inl (.go hl hr p)⟩

theorem Normal.prepend (e : Rot a b) (nd : (b ++ x::c).Nodup)
    (p : Normal k (x::t) (b ++ x::c) w z) :
    Normal (1+k) (x::t) (a ++ x::c) w z := by
  obtain ⟨i,le,p|p⟩ := p
  · cases i with
    | zero =>
      cases p
      exact (start e .done).mono (by omega)
    | succ i =>
      obtain ⟨l,r,rfl,_,_,q⟩ := p.peel nd
      exact (start (e.trans ⟨l,r,rfl,rfl⟩) q).mono (by omega)
  · exact (start e p).mono (by omega)

private theorem prepend_all (p : Walk i u v w z) (h : Basic u v)
    (r : Normal j w z a b) : Normal (i+j) u v a b := by
  induction p generalizing j with
  | stay => exact r.mono (by omega)
  | top x t a b c =>
    exact Normal.prepend ⟨a,b,rfl,rfl⟩ ((Walk.top x t a b c).basic h).flip.nodup r
  | bottom x t a b c =>
    exact (Normal.prepend ⟨a,b,rfl,rfl⟩ ((Walk.bottom x t a b c).basic h).nodup r.flip).flip
  | join p _ l m =>
    rw [Nat.add_assoc]
    exact l h (m (p.basic h) r)

theorem Walk.normal (p : Walk k u v w z) (h : Basic u v) : Normal k u v w z := by
  simpa using prepend_all p h (j := 0) ⟨_,Nat.le_refl _,.inl .done⟩

end Qwe.Rauzy.Plain
