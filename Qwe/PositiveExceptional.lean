import Qwe.PositiveWheel

/-! The two exceptional standard forms of Appendix B on the original
names. Their standard returns are the singleton and the cyclic family. -/
namespace Qwe.Rauzy.Plain
variable {x y k p q i j : Nat} {u v w z a b c d r s t : Row}

private def Closed (k : Nat) :=
  ∀ {p q x : Nat} {a w z : Row}, Basic (twin p x a q) (twin q x a.reverse p) →
    Walk k (twin p x a q) (twin q x a.reverse p) (p::w) (q::z) →
    ∃ y b, Rot (x::a) (y::b) ∧ p::w = twin p y b q ∧ q::z = twin q y b.reverse p

private theorem closed_top (ih : ∀ j < k, Closed j)
    (h : Basic (twin p x a q) (twin q x a.reverse p))
    (path : Alt i (twin p x a q) (twin q x a.reverse p) (p::w) (q::z)) (le : i ≤ k) :
    ∃ y b, Rot (x::a) (y::b) ∧ p::w = twin p y b q ∧ q::z = twin q y b.reverse p := by
  cases i with
  | zero =>
    cases path
    exact ⟨x,a,.refl _,rfl,rfl⟩
  | succ i =>
    obtain ⟨y,c,d,j,lt,rfl,go⟩ := twin_restrict h path
    obtain ⟨t,r,cycle,l,u⟩ := ih j (by omega) ((twin_shift ..).basic h) go
    exact ⟨t,r,(show Rot (x::(c ++ y::d)) (y::(d ++ x::c)) from
      ⟨x::c,y::d,rfl,rfl⟩).trans cycle,l,u⟩

private theorem closed (k : Nat) : Closed k := by
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro p q x a w z h path
    obtain ⟨i,le,d|d⟩ := path.normal h
    · exact closed_top ih h d le
    · have h' : Basic (twin q x a.reverse p) (twin p x a.reverse.reverse q) := by
        simpa using h.flip
      obtain ⟨y,r,cycle,u,v⟩ := closed_top ih h' (by simpa using d) le
          (w := z) (z := w)
      exact ⟨y,r.reverse,by simpa using cycle.mirror,v,by simpa using u⟩

theorem twin_join (p q : Nat) (cycle : Rot (x::a) (y::b)) :
    Walk 4 (twin p x a q) (twin q x a.reverse p)
      (twin p y b q) (twin q y b.reverse p) := by
  obtain ⟨l,r,h,k⟩ := cycle
  by_cases hl : l = []
  · subst l; simp at h k; rw [←h] at k; cases k; exact .stay
  by_cases hr : r = []
  · subst r; simp at h k; rw [←h] at k; cases k; exact .stay
  obtain ⟨c,rfl,rfl⟩ := (List.cons_eq_append_iff.mp h).resolve_left (fun e => hl e.1)
  obtain ⟨d,rfl,rfl⟩ := (List.cons_eq_append_iff.mp k).resolve_left (fun e => hr e.1)
  exact twin_shift ..

theorem twin_iff (h : Basic (twin p x a q) (twin q x a.reverse p)) :
    (∃ i, Walk i (twin p x a q) (twin q x a.reverse p) (p::w) (q::z)) ↔
    ∃ y b, Rot (x::a) (y::b) ∧ p::w = twin p y b q ∧ q::z = twin q y b.reverse p := by
  constructor
  · rintro ⟨i,d⟩; exact closed i h d
  · rintro ⟨y,b,cycle,l,r⟩
    rw [l,r]; exact ⟨4,twin_join p q cycle⟩

def Exceptional (u v : Row) : Prop :=
  (∃ p q a, u = p::(a ++ [q]) ∧ v = q::(a.reverse ++ [p])) ∨
    (∃ p q x a, u = twin p x a q ∧ v = twin q x a.reverse p)

theorem Exceptional.return (e : Exceptional u v) (h : Basic u v)
    (path : Walk k u v w z) (std : StdForm w z) :
    Exceptional w z ∧ Walk 4 u v w z := by
  rcases e with ⟨p,q,a,rfl,rfl⟩ | ⟨p,q,x,a,rfl,rfl⟩
  · obtain ⟨c,d,rfl,rfl⟩ := StdForm.align path std
    obtain ⟨ec,ed⟩ := reverse_fixed h path
    rw [ec,ed]
    exact ⟨.inl ⟨_,_,_,rfl,rfl⟩,.stay⟩
  · obtain ⟨c,d,rfl,rfl⟩ := StdForm.align (x := p) (y := q)
      (a := x::a) (b := x::a.reverse) path std
    obtain ⟨y,b,cycle,l,r⟩ := closed k h path
    rw [l,r]
    exact ⟨.inr ⟨_,_,_,_,rfl,rfl⟩,twin_join p q cycle⟩

end Qwe.Rauzy.Plain
