import Qwe.PositiveDiagonal

/-! On standard forms one can transfer a parallel label immediately
before a designated terminal in both rows, at an additive cost of at
most five rotations. Inserting the label there lifts any walk without
changing its run budget. -/
namespace Qwe.Rauzy.Plain
variable {x y k p q : Nat} {u v w z a b c d r s t : Row}

def put (x y i : Nat) : Row := if i = y then [x,i] else [i]

def attach (x y : Nat) (u : Row) : Row := u.flatMap (put x y)

theorem attach_miss (x : Nat) (e : y ∉ u) : attach x y u = u := by
  induction u with
  | nil => rfl
  | cons i u ih =>
    simp at e
    exact (show attach x y (i::u) = i::attach x y u by simp [attach,put,Ne.symm e.1]).trans
      (congrArg _ (ih e.2))

theorem Walk.lift (p : Walk k u v w z) (x y : Nat) :
    Walk k (attach x y u) (attach x y v) (attach x y w) (attach x y z) := by
  induction p with
  | stay => exact .stay
  | top i t a b c =>
    by_cases eq : i = y
    · subst i
      simpa [attach,put] using Walk.top x (y::attach x y t) (attach x y a) (attach x y b)
        (y::attach x y c)
    · simpa [attach,put,eq] using Walk.top i (attach x y t) (attach x y a) (attach x y b)
        (attach x y c)
  | bottom i t a b c =>
    by_cases eq : i = y
    · subst i
      simpa [attach,put] using Walk.bottom x (y::attach x y t) (attach x y a) (attach x y b)
        (y::attach x y c)
    · simpa [attach,put,eq] using Walk.bottom i (attach x y t) (attach x y a) (attach x y b)
        (attach x y c)
  | join _ _ l r => exact l.join r

/-- Move a parallel label x before y to the two tails, leaving
all other labels in their exact orders in both rows. -/
theorem transfer (x y p q : Nat) (a b c d : Row) :
    Walk 4 (p::(a ++ x::y::(c ++ [q]))) (q::(b ++ x::y::(d ++ [p])))
      (p::(a ++ y::(c ++ [x,q]))) (q::(b ++ y::(d ++ [x,p]))) := by
  have one : Walk 1 (p::(a ++ x::y::(c ++ [q]))) (q::(b ++ x::y::(d ++ [p])))
      (p::(a ++ x::y::(c ++ [q]))) (y::(d ++ q::(b ++ [x,p]))) := by
    simpa using Walk.top p (a ++ x::y::(c ++ [q])) (q::(b ++ [x])) (y::d) []
  have two : Walk 1 (p::(a ++ x::y::(c ++ [q]))) (y::(d ++ q::(b ++ [x,p])))
      (x::p::(a ++ y::(c ++ [q]))) (y::(d ++ q::(b ++ [x,p]))) := by
    simpa using Walk.bottom y (d ++ q::(b ++ [x,p])) (p::a) [x] (c ++ [q])
  have three : Walk 1 (x::p::(a ++ y::(c ++ [q]))) (y::(d ++ q::(b ++ [x,p])))
      (x::p::(a ++ y::(c ++ [q]))) (q::(b ++ y::(d ++ [x,p]))) := by
    simpa using Walk.top x (p::(a ++ y::(c ++ [q]))) (y::d) (q::b) [p]
  have four : Walk 1 (x::p::(a ++ y::(c ++ [q]))) (q::(b ++ y::(d ++ [x,p])))
      (p::(a ++ y::(c ++ [x,q]))) (q::(b ++ y::(d ++ [x,p]))) := by
    simpa using Walk.bottom q (b ++ y::(d ++ [x,p])) [x] (p::(a ++ y::c)) []
  exact ((one.join two).join three).join four

theorem after_form (nd : (p::(a ++ [q])).Nodup)
    (h : after x (p::(a ++ [q])) = some y) (ne : x ≠ p) :
    (y = q ∧ ∃ b, a = b ++ [x]) ∨ (y ≠ q ∧ ∃ b c, a = b ++ x::y::c) := by
  rw [after,ite_eq_right (Ne.symm ne)] at h
  obtain ⟨b,c,eq⟩ := after_decompose h
  have fresh := (List.nodup_append.mp (List.nodup_cons.mp nd).2).2.2
  cases c with
  | nil =>
    have endpt := congrArg List.getLast? eq
    simp [List.getLast?_append] at endpt
    subst y
    exact .inl ⟨rfl,b,List.append_cancel_right (by simpa using eq)⟩
  | cons i c =>
    obtain ⟨l,e⟩ : ∃ z, (i::c).getLast? = some z := ⟨_,List.getLast?_eq_some_getLast (by simp)⟩
    obtain ⟨r,e⟩ := List.getLast?_eq_some_iff.mp e
    rw [e] at eq
    have endpt := congrArg List.getLast? eq
    simp only [←List.cons_append,←List.append_assoc,List.getLast?_append,List.getLast?_singleton,
      Option.or,Option.some.injEq] at endpt
    subst l
    have ax : a = b ++ x::y::r := List.append_cancel_right (by simpa using eq)
    exact .inr ⟨fun h => fresh y (by simp [ax]) q List.mem_cons_self h,b,r,ax⟩

theorem Diagonal.inner (d : Diagonal x (p::(a ++ [q])) (q::(b ++ [p])))
    (h : Basic (p::(a ++ [q])) (q::(b ++ [p]))) : x ≠ p ∧ x ≠ q := by
  have last : ∀ {r i j : Nat} {A : Row}, (r::(A ++ [i])).Nodup →
      after i (r::(A ++ [i])) ≠ some j := by
    intro r i j A nd
    have nm : i ∉ r::A :=
      fun m => (List.nodup_append.mp (show ((r::A) ++ [i]).Nodup by simpa using nd)).2.2
        i m i List.mem_cons_self rfl
    rw [← List.cons_append,after_skip _ _ _ nm]
    simp [after]
  rcases d with ⟨i,l,r⟩ | ⟨l,r⟩
  · exact ⟨fun e => last h.flip.nodup (e ▸ r),fun e => last h.nodup (e ▸ l)⟩
  · exact ⟨fun e => last h.flip.nodup (e ▸ r),fun e => last h.nodup (e ▸ l)⟩

private theorem erase_last (nd : (a ++ [x]).Nodup) : cut x (a ++ [x]) = a := by
  have m : x ∉ a := fun i => (List.nodup_append.mp nd).2.2 x i x List.mem_cons_self rfl
  simpa [cut] using cut_skip x a m

private theorem erase_adj (nd : (a ++ x::b).Nodup) : cut x (a ++ x::b) = a ++ b := by
  obtain ⟨_,nd',ns⟩ := List.nodup_append.mp nd
  have m : x ∉ a := fun i => ns x i x List.mem_cons_self rfl
  have n := (List.nodup_cons.mp nd').1
  have e := cut_skip x a m
  have f := cut_skip x b n
  unfold cut at e f ⊢
  simp [e,f]

theorem to_tails (d : Diagonal x (p::(a ++ [q])) (q::(b ++ [p])))
    (h : Basic (p::(a ++ [q])) (q::(b ++ [p]))) :
    Walk 4 (p::(a ++ [q])) (q::(b ++ [p]))
      (p::(cut x a ++ [x,q])) (q::(cut x b ++ [x,p])) := by
  obtain ⟨xp,xq⟩ := d.inner h
  have nd := (List.nodup_append.mp (List.nodup_cons.mp h.nodup).2).1
  have nf := (List.nodup_append.mp (List.nodup_cons.mp h.flip.nodup).2).1
  have nq : p ≠ q := fun e => (List.nodup_cons.mp h.nodup).1 (by simp [e])
  rcases d with ⟨i,l,r⟩ | ⟨l,r⟩
  · have top := after_form h.nodup l xp
    have bot := after_form h.flip.nodup r xq
    rcases top with ⟨e,_⟩ | ⟨_,u,w,rfl⟩
    · exact False.elim ((show after x (q::(b ++ [p])) ≠ some q by
        intro eq
        rcases after_form h.flip.nodup eq xq with h | ⟨_,u,w,rfl⟩
        · exact nq h.1.symm
        · exact (List.nodup_cons.mp h.flip.nodup).1 (by simp)) (e ▸ r))
    rcases bot with ⟨e,_⟩ | ⟨_,v,z,rfl⟩
    · exact False.elim ((List.nodup_cons.mp h.nodup).1 (by simp [e]))
    rw [erase_adj nd,erase_adj nf]
    simpa using transfer x i p q u v w z
  · obtain ⟨_,u,rfl⟩ := (after_form h.nodup (y := q) l xp).resolve_right (fun h => h.1 rfl)
    obtain ⟨_,v,rfl⟩ := (after_form h.flip.nodup (y := p) r xq).resolve_right (fun h => h.1 rfl)
    rw [erase_last nd,erase_last nf]
    simp only [List.append_assoc,List.cons_append,List.nil_append]
    exact .stay

end Qwe.Rauzy.Plain
