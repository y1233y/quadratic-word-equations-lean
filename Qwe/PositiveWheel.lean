import Qwe.PositiveTrap

/-! The second exceptional standard form. One common middle head
followed by opposite orders. A proper return shifts the middle names. -/
namespace Qwe.Rauzy.Plain
variable {x y k p q i j : Nat} {u v w z a b c d r s t : Row}

def twin (p x : Nat) (a : Row) (q : Nat) := p::x::(a ++ [q])

def midTop (p x y : Nat) (c d : Row) (q : Nat) := x::(c ++ p::y::(d ++ [q]))
def midBot (p x y : Nat) (c d : Row) (q : Nat) :=
  y::(c.reverse ++ q::x::(d.reverse ++ [p]))

theorem twin_first (p x y q : Nat) (c d : Row) :
    Walk 1 (twin p x (c ++ y::d) q) (twin q x (c ++ y::d).reverse p)
      (twin p x (c ++ y::d) q) (midBot p x y c d q) := by
  simpa [twin,midBot] using Walk.top p (x::((c ++ y::d) ++ [q]))
    (q::x::d.reverse) (y::c.reverse) []

theorem twin_second (p x y q : Nat) (c d : Row) :
    Walk 1 (twin p x (c ++ y::d) q) (midBot p x y c d q)
      (midTop p x y c d q) (midBot p x y c d q) := by
  simpa [twin,midTop,midBot] using Walk.bottom y (c.reverse ++ q::x::(d.reverse ++ [p]))
    [p] (x::c) (d ++ [q])

theorem twin_third (p x y q : Nat) (c d : Row) :
    Walk 1 (midTop p x y c d q) (midBot p x y c d q)
      (midTop p x y c d q) (twin q y (d ++ x::c).reverse p) := by
  simpa [twin,midTop,midBot] using Walk.top x (c ++ p::y::(d ++ [q]))
    (y::c.reverse) [q] (d.reverse ++ [p])

theorem twin_fourth (p x y q : Nat) (c d : Row) :
    Walk 1 (midTop p x y c d q) (twin q y (d ++ x::c).reverse p)
      (twin p y (d ++ x::c) q) (twin q y (d ++ x::c).reverse p) := by
  simpa [twin,midTop] using Walk.bottom q (y::((d ++ x::c).reverse ++ [p]))
    (x::c) (p::y::d) []

theorem twin_shift (p x y q : Nat) (c d : Row) :
    Walk 4 (twin p x (c ++ y::d) q) (twin q x (c ++ y::d).reverse p)
      (twin p y (d ++ x::c) q) (twin q y (d ++ x::c).reverse p) :=
  (((twin_first ..).join (twin_second ..)).join (twin_third ..)).join (twin_fourth ..)

private theorem after_two
    (h : Basic (midTop p x y c d q) (midBot p x y c d q))
    (path : Alt k (midTop p x y c d q) (midBot p x y c d q) (p::w) (q::z)) :
    ∃ j ≤ k, Walk j (twin p y (d ++ x::c) q) (twin q y (d ++ x::c).reverse p) (p::w) (q::z) := by
  have xp : x ≠ p := fun e => (List.nodup_cons.mp h.nodup).1 (by simp [e])
  have path' : Alt k (x::(c ++ p::y::(d ++ [q])))
      (((y::c.reverse) ++ [q]) ++ x::(d.reverse ++ [p])) (p::w) (q::z) := by
    simpa [midTop,midBot] using path
  obtain ⟨j,l,r,rfl,e,n,m,tail⟩ := path'.opening
    (by simpa [midBot] using h.flip.nodup) (.inl (by simp [Ne.symm xp]))
  obtain ⟨a,rfl,ea⟩ := (List.cons_eq_append_iff.mp e).resolve_left (fun h => n h.1)
  rcases List.append_eq_append_iff.mp ea with ⟨b,rfl,eq⟩ | ⟨b,eq,rfl⟩
  · rcases List.singleton_eq_append_iff.mp eq with ⟨rfl,rfl⟩ | ⟨_,e⟩
    · have rest : Alt j (twin q y (d ++ x::c).reverse p) (midTop p x y c d q)
          (q::z) (p::w) := by simpa [twin,midTop] using tail
      exact ⟨1+j,by omega,(twin_fourth ..).rev.join rest.walk.flip⟩
    · exact False.elim (m e)
  · cases b with
    | nil =>
      simp at eq
      subst a
      have rest : Alt j (twin q y (d ++ x::c).reverse p) (midTop p x y c d q)
          (q::z) (p::w) := by simpa [twin,midTop] using tail
      exact ⟨1+j,by omega,(twin_fourth ..).rev.join rest.walk.flip⟩
    | cons i b =>
      have ec : c = b.reverse ++ i::a.reverse := by simpa using decomp_rev eq
      subst c
      have next : Alt j (i::(b ++ q::y::(a ++ x::(d.reverse ++ [p]))))
          (x::(b.reverse ++ i::(a.reverse ++ p::y::(d ++ [q])))) (q::z) (p::w) := by
        simpa using tail
      have one := Walk.top x ((b.reverse ++ i::a.reverse) ++ p::y::(d ++ [q]))
        (y::a) ((i::b) ++ [q]) (d.reverse ++ [p])
      have hh := one.basic (by simpa [midTop,midBot] using h)
      have bad := (next.trap (by simpa using hh.flip)).1 q rfl
      have miss := (List.nodup_append.mp (List.nodup_cons.mp h.flip.nodup).2).2.2
      exact False.elim (miss q (by simp at bad ⊢; grind) _ List.mem_cons_self rfl)

private theorem after_one
    (h : Basic (twin p x (c ++ y::d) q) (midBot p x y c d q))
    (path : Alt k (midBot p x y c d q) (twin p x (c ++ y::d) q) (q::z) (p::w)) :
    ∃ j < k, Walk j (twin p y (d ++ x::c) q) (twin q y (d ++ x::c).reverse p) (p::w) (q::z) := by
  have yq : y ≠ q := fun e => (List.nodup_cons.mp h.flip.nodup).1 (by simp [e])
  have path' : Alt k (y::(c.reverse ++ q::x::(d.reverse ++ [p])))
      ((p::x::c) ++ y::(d ++ [q])) (q::z) (p::w) := by
    simpa [twin,midBot] using path
  obtain ⟨j,l,r,rfl,e,n,m,tail⟩ := path'.opening
    (by simpa [twin] using h.nodup) (.inl (by simp [Ne.symm yq]))
  obtain ⟨a,rfl,ea⟩ := (List.cons_eq_append_iff.mp e).resolve_left (fun h => n h.1)
  rcases List.cons_eq_append_iff.mp ea with ⟨rfl,rfl⟩ | ⟨u,rfl,rfl⟩
  · have rest : Alt j (midTop p x y c d q) (midBot p x y c d q) (p::w) (q::z) := by
      simpa [midTop,midBot] using tail
    simpa [Nat.lt_succ_iff] using after_two ((twin_second ..).basic h) rest
  · obtain ⟨i,b,rfl⟩ := List.exists_cons_of_ne_nil m
    have next : Alt j (i::(b ++ p::x::(u ++ y::(d ++ [q]))))
        (y::(b.reverse ++ i::(u.reverse ++ q::x::(d.reverse ++ [p])))) (p::w) (q::z) := by
      simpa using tail
    have one := Walk.bottom y ((u ++ i::b).reverse ++ q::x::(d.reverse ++ [p]))
      (p::x::u) (i::b) (d ++ [q])
    have hh := one.basic (by simpa [twin,midBot] using h)
    have bad := (next.trap (by simpa using hh)).1 p rfl
    exact False.elim ((List.nodup_cons.mp h.nodup).1 (by simp at bad ⊢; grind))

theorem twin_restrict
    (h : Basic (twin p x a q) (twin q x a.reverse p))
    (path : Alt (k+1) (twin p x a q) (twin q x a.reverse p) (p::w) (q::z)) :
    ∃ y c d j, j < k ∧ a = c ++ y::d ∧
      Walk j (twin p y (d ++ x::c) q) (twin q y (d ++ x::c).reverse p) (p::w) (q::z) := by
  have path' : Alt (k+1) (p::x::(a ++ [q])) ((q::x::a.reverse) ++ p::[]) (p::w) (q::z) := path
  obtain ⟨l,r,e,n,m,tail⟩ := path'.peel h.flip.nodup
  obtain ⟨b,rfl,eb⟩ := (List.cons_eq_append_iff.mp e).resolve_left (fun h => n h.1)
  rcases List.cons_eq_append_iff.mp eb with ⟨rfl,rfl⟩ | ⟨b,rfl,ec⟩
  · have xq : x ≠ q := fun eq => (List.nodup_cons.mp h.flip.nodup).1 (by simp [eq])
    have tail' : Alt k (x::(a.reverse ++ [q,p])) ([p] ++ x::(a ++ [q])) (q::z) (p::w) := by
      simpa using tail
    obtain ⟨_,l,r,_,s,hl,hr,_⟩ := tail'.opening h.nodup (.inl (by simp [Ne.symm xq]))
    exact False.elim (by simp [List.singleton_eq_append_iff,hl,hr] at s)
  · obtain ⟨y,c,rfl⟩ := List.exists_cons_of_ne_nil m
    have ea : a = c.reverse ++ y::b.reverse := by simpa using decomp_rev ec
    subst a
    have next : Alt k (midBot p x y c.reverse b.reverse q)
        (twin p x (c.reverse ++ y::b.reverse) q) (q::z) (p::w) := by
      simpa [midBot,twin] using tail
    obtain ⟨j,le,go⟩ := after_one ((twin_first ..).basic h) next
    exact ⟨y,c.reverse,b.reverse,j,le,rfl,go⟩

end Qwe.Rauzy.Plain
