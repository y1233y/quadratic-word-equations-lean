import Qwe.PositiveTurns

/-! A reversed pair of exposed intervals forces every later head
in a reduced rotation sequence to stay in the interval. -/
namespace Qwe.Rauzy.Plain
variable {x y k p q i j : Nat} {u v w z a b c d r s t : Row}

theorem decomp_rev (e : a.reverse = b ++ c) : a = c.reverse ++ b.reverse := by
  simpa using congrArg List.reverse e

theorem split_rev (e : x::a.reverse = b ++ c) (l : b ≠ []) (r : c ≠ []) :
    ∃ i f g, a = f.reverse ++ i::g.reverse ∧ b = x::g ∧ c = i::f := by
  obtain ⟨i,f,rfl⟩ := List.exists_cons_of_ne_nil r
  obtain ⟨g,rfl,h⟩ := (List.cons_eq_append_iff.mp e).resolve_left (fun h => l h.1)
  exact ⟨i,f,g,by simpa using decomp_rev h,rfl,rfl⟩

theorem Alt.trap (path : Alt k (x::(a ++ t)) (y::(a.reverse ++ x::r)) w z)
    (h : Basic (x::(a ++ t)) (y::(a.reverse ++ x::r))) :
    (∀ i, w.head? = some i → i ∈ x::a) ∧ (∀ i, z.head? = some i → i ∈ y::a) := by
  induction k generalizing x y a t r w z with
  | zero => cases path; simp
  | succ k ih =>
    have path' : Alt (k+1) (x::(a ++ t)) ((y::a.reverse) ++ x::r) w z := path
    obtain ⟨l,s,e,u,v,d⟩ := path'.peel h.flip.nodup
    obtain ⟨i,f,g,rfl,rfl,rfl⟩ := split_rev e u v
    have next : Alt k (i::(f ++ y::(g ++ x::r))) (x::(f.reverse ++ i::(g.reverse ++ t))) z w := by
      simpa using d
    have prev : Basic (x::(f.reverse ++ i::(g.reverse ++ t))) (y::(g ++ i::(f ++ x::r))) := by
      simpa using h
    have one : Walk 1 (x::(f.reverse ++ i::(g.reverse ++ t))) (y::(g ++ i::(f ++ x::r)))
        (x::(f.reverse ++ i::(g.reverse ++ t))) (i::(f ++ y::(g ++ x::r))) := by
      simpa using Walk.top x (f.reverse ++ i::(g.reverse ++ t)) (y::g) (i::f) r
    obtain ⟨j,d⟩ := ih next (one.basic prev).flip
    constructor
    · intro m eq
      have hit := d m eq
      simp at hit ⊢
      exact hit.imp id .inl
    · intro m eq
      have hit := j m eq
      simp at hit ⊢
      rcases hit with h' | h'
      · exact .inr (.inr (.inl h'))
      · exact .inr (.inl h')

theorem Alt.trap_out (path : Alt k (x::(a ++ t)) (y::(a.reverse ++ x::r)) w z)
    (h : Basic (x::(a ++ t)) (y::(a.reverse ++ x::r))) (pos : 0 < k)
    (same : z.head? = some y) : False := by
  cases k with
  | zero => contradiction
  | succ k =>
    have path' : Alt (k+1) (x::(a ++ t)) ((y::a.reverse) ++ x::r) w z := path
    obtain ⟨l,s,e,u,v,d⟩ := path'.peel h.flip.nodup
    obtain ⟨i,f,g,rfl,rfl,rfl⟩ := split_rev e u v
    have next : Alt k (i::(f ++ y::(g ++ x::r))) (x::(f.reverse ++ i::(g.reverse ++ t))) z w := by
      simpa using d
    have prev : Basic (x::(f.reverse ++ i::(g.reverse ++ t))) (y::(g ++ i::(f ++ x::r))) := by
      simpa using h
    have one : Walk 1 (x::(f.reverse ++ i::(g.reverse ++ t))) (y::(g ++ i::(f ++ x::r)))
        (x::(f.reverse ++ i::(g.reverse ++ t))) (i::(f ++ y::(g ++ x::r))) := by
      simpa using Walk.top x (f.reverse ++ i::(g.reverse ++ t)) (y::g) (i::f) r
    have bad := (next.trap (one.basic prev).flip).1 y same
    exact (List.nodup_cons.mp prev.flip.nodup).1 (by simp at bad ⊢; grind)

theorem reverse_fixed (h : Basic (p::(a ++ [q])) (q::(a.reverse ++ [p])))
    (path : Walk k (p::(a ++ [q])) (q::(a.reverse ++ [p])) (p::w) (q::z)) :
    w = a ++ [q] ∧ z = a.reverse ++ [p] := by
  obtain ⟨i,_,d|d⟩ := path.normal h
  · cases i with
    | zero => cases d; simp
    | succ i => exact False.elim (d.trap_out h (by omega) rfl)
  · have d' : Alt i (q::(a.reverse ++ [p])) (p::(a.reverse.reverse ++ [q])) (q::z) (p::w) := by
      simpa using d
    cases i with
    | zero => cases d; simp
    | succ i => exact False.elim (d'.trap_out (by simpa using h.flip) (by omega) rfl)

end Qwe.Rauzy.Plain
