import Qwe.ReturnIdentify

/-! §11.2. A single positive win preserves the inside occurrences
and the last member of K in each row. This includes moves exposing
another negative head in the middle of a rotation. -/
namespace Qwe.Rauzy.Return.Paper

variable {s t : State} {a : Act} {d : Bool}

/-- At or before the last active name, including that name itself. -/
def Inside (s : State) (b : Bool) (i : Nat) :=
  ∃ j, Active s j ∧ pos s b i ≤ pos s b j

def LastActive (s : State) (b : Bool) (i : Nat) :=
  Active s i ∧ ∀ j, Active s j → pos s b j ≤ pos s b i

private theorem rotate_prefix {p q r : List Nat} {x : Nat} (perm : p.Perm q)
    (nd : (p ++ x :: r).Nodup) (i : Nat) :
    ((p ++ x :: r).idxOf i < (p ++ x :: r).idxOf x ∧
     (q ++ x :: r).idxOf i < (q ++ x :: r).idxOf x) ∨
    ((p ++ x :: r).idxOf x ≤ (p ++ x :: r).idxOf i ∧
     (q ++ x :: r).idxOf x ≤ (q ++ x :: r).idxOf i ∧
     (p ++ x :: r).idxOf i = (q ++ x :: r).idxOf i) := by
  have hp : x ∉ p := fun h => (List.nodup_append.mp nd).2.2 _ h _ List.mem_cons_self rfl
  have hq : x ∉ q := fun h => hp (perm.mem_iff.mpr h)
  by_cases m : i ∈ p
  · left
    have n := perm.mem_iff.mp m
    simpa [List.idxOf_append,hp,hq,m,n] using
      And.intro (List.idxOf_lt_length_of_mem m) (List.idxOf_lt_length_of_mem n)
  · right
    have n : i ∉ q := fun h => m (perm.mem_iff.mpr h)
    simp [List.idxOf_append,hp,hq,m,n,perm.length_eq]

private theorem position (l : Layout s a.2 t d) (v : Valid s) (h : a.2.negWin = false)
    (b : Bool) (i : Nat) :
    (pos s b i < pos s b a.2.winner ∧ pos t b i < pos t b a.2.winner) ∨
    (pos s b a.2.winner ≤ pos s b i ∧ pos t b a.2.winner ≤ pos t b i ∧
      pos s b i = pos t b i) := by
  rcases nondist d b with rfl|rfl
  · rw [l.wins,l.wins]
    omega
  obtain ⟨u,w,old,new⟩ := l.initial
  simp only [h,Bool.false_eq_true,ite_false] at new
  have nd := nodup v (!d)
  rw [old] at nd
  have perm : (a.2.loser :: u).Perm (u ++ [a.2.loser]) :=
    by simpa using (List.perm_middle (a := a.2.loser) (l₁ := u) (l₂ := [])).symm
  simp only [pos,old,new]
  simpa only [List.cons_append,List.append_assoc,List.nil_append] using
    rotate_prefix (x := a.2.winner) (r := w) perm nd i

/-- The winner belongs to K. The prefix that rotates lies strictly
before that winner, and all remaining positions are fixed. -/
theorem inside_step (m : Move s a t) (v : Valid s) (h : a.2.negWin = false)
    (b : Bool) (i : Nat) :
    (Inside s b i ↔ Inside t b i) ∧ (Inner s b i ↔ Inner t b i) ∧
    (LastActive s b i ↔ LastActive t b i) ∧ (LastActive s b i → pos s b i = pos t b i) := by
  obtain ⟨d,l⟩ := layout m v
  have hw := m.active_head v (i := a.2.winner) (.inl rfl) ((flags m v).1.trans h)
  have kw := (m.active v h _).mpr hw
  rcases position (a := a) l v h b i with ⟨old,new⟩|⟨old,new,eq⟩
  · have off : ¬LastActive s b i := fun z => Nat.not_le_of_lt old (z.2 _ hw)
    have after : ¬LastActive t b i := fun z => Nat.not_le_of_lt new (z.2 _ kw)
    exact ⟨iff_of_true ⟨_,hw,Nat.le_of_lt old⟩ ⟨_,kw,Nat.le_of_lt new⟩,
      iff_of_true ⟨_,hw,old⟩ ⟨_,kw,new⟩,iff_of_false off after,fun z => False.elim (off z)⟩
  · have le (j) : pos s b i ≤ pos s b j ↔ pos t b i ≤ pos t b j := by
      rcases position (a := a) l v h b j with ⟨_,_⟩|⟨_,_,_⟩ <;> omega
    have lt (j) : pos s b i < pos s b j ↔ pos t b i < pos t b j := by
      rcases position (a := a) l v h b j with ⟨_,_⟩|⟨_,_,_⟩ <;> omega
    have ge (j) : pos s b j ≤ pos s b i ↔ pos t b j ≤ pos t b i := by
      have := lt j
      omega
    refine ⟨?_,?_,?_,fun _ => eq⟩
    · simp only [Inside,le,m.active v h]
    · simp only [Inner,lt,m.active v h]
    · simp only [LastActive,ge,m.active v h]

end Qwe.Rauzy.Return.Paper
