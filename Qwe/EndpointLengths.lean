import Qwe.Endpoint

/-! The converse direction of §3.3. Count the added lengths over
occurrences. Each nonempty variable pad contributes twice, so it fits in
the common word. A tie at the heads forces the target itself. -/
namespace Qwe.Endpoint

variable {s t : Pair} {p : Pads} {w : List Nat} {x y : Letter} {u v l : Row}

private def extra (p : Pads) : Row → Nat
  | [] => 0
  | x :: t => (p x.1).length + extra p t

private theorem extra_append (p : Pads) (u v : Row) :
    extra p (u ++ v) = extra p u + extra p v := by
  induction u with
  | nil => simp [extra]
  | cons x u ih => simp [extra,ih,Nat.add_assoc]

private theorem cons_expansion (p : Pads) (x : Letter) (u : Row) :
    expand p (x::u) = p x.1 ++ x.2 :: expand p u := by
  simp [expand]

private theorem expanded_length (p : Pads) (u : Row) :
    (expand p u).length = extra p u + u.length := by
  induction u with
  | nil => rfl
  | cons x u ih => rw [cons_expansion,List.length_append,List.length_cons,ih,extra,List.length_cons]; omega

private theorem expand_empty (h : extra p u = 0) : expand p u = u.map Prod.snd := by
  induction u with
  | nil => rfl
  | cons x u ih =>
    rw [extra,Nat.add_eq_zero_iff] at h
    rw [cons_expansion,List.length_eq_zero_iff.mp h.1,ih h.2]
    rfl

private theorem length_balance (perm : (flat s).Perm (flat t)) (h : Holds s t p w) :
    extra p (flat s) = 2 * w.length := by
  have len := perm.length_eq
  have up := congrArg List.length h.2.1
  have dn := congrArg List.length h.2.2
  simp only [flat,extra_append,expanded_length,List.length_append,List.length_map] at len up dn ⊢
  omega

private theorem contribution (i : Nat) (p : Pads) (l : Row) :
    occ i (l.map Prod.fst) * (p (.var i)).length ≤ extra p l := by
  induction l with
  | nil => simp [extra,occ]
  | cons x l ih =>
    rw [List.map_cons,occ,Nat.add_mul,extra]
    split
    next e => rw [e,Nat.one_mul]; omega
    next => rw [Nat.zero_mul]; omega

theorem pad_le (perm : (flat s).Perm (flat t)) (h : Holds s t p w) (a : Sym) :
    (p a).length ≤ w.length := by
  cases a with
  | con c => simp [h.1.1 c]
  | var i =>
    by_cases e : p (.var i) = []
    · simp [e]
    have two := h.1.2 i e
    have bound := contribution i p (flat s)
    rw [two,length_balance perm h] at bound
    omega

private theorem tag_unique (nd : (l.map Prod.snd).Nodup)
    (mx : x ∈ l) (my : y ∈ l) (eq : x.2 = y.2) : x = y := by
  induction l with
  | nil => contradiction
  | cons z l ih =>
    have h := List.nodup_cons.mp nd
    rcases List.mem_cons.mp mx with rfl|a <;> rcases List.mem_cons.mp my with rfl|b
    · rfl
    · exact False.elim (h.1 (List.mem_map.mpr ⟨_,b,eq.symm⟩))
    · exact False.elim (h.1 (List.mem_map.mpr ⟨_,a,eq⟩))
    · exact ih h.2 a b

private theorem read_tags (nd : (l.map Prod.snd).Nodup)
    (hu : u ⊆ l) (hv : v ⊆ l) (e : u.map Prod.snd = v.map Prod.snd) : u = v := by
  induction u generalizing v with
  | nil => exact (List.map_eq_nil_iff.mp e.symm).symm
  | cons x u ih =>
    cases v with
    | nil => contradiction
    | cons y v =>
      obtain ⟨eq,rest⟩ := List.cons.inj e
      have same := tag_unique nd (hu List.mem_cons_self) (hv List.mem_cons_self) eq
      rw [same]
      exact congrArg (List.cons y) (ih
        (fun _ m => hu (List.mem_cons_of_mem _ m))
        (fun _ m => hv (List.mem_cons_of_mem _ m)) rest)

private theorem reached (nd : (keys s).Nodup) (perm : (flat s).Perm (flat t))
    (a : s.1.map Prod.snd = t.1.map Prod.snd) (b : s.2.map Prod.snd = t.2.map Prod.snd) :
    s = t := by
  refine Prod.ext ?_ ?_
  · exact read_tags nd (List.subset_append_left _ _)
      ((List.subset_append_left _ _).trans perm.symm.subset) a
  · exact read_tags nd (List.subset_append_right _ _)
      ((List.subset_append_right _ _).trans perm.symm.subset) b


private theorem empty_target (nd : (keys s).Nodup) (perm : (flat s).Perm (flat t))
    (h : Holds s t p []) : s = t := by
  have e := length_balance perm h
  rw [flat,extra_append,List.length_nil,Nat.mul_zero,Nat.add_eq_zero_iff] at e
  exact reached nd perm ((expand_empty e.1).symm.trans h.2.1)
    ((expand_empty e.2).symm.trans h.2.2)

private theorem tag_inside {r : List Nat} (e : expand p (x::u) = w ++ r)
    (lt : (p x.1).length < w.length) :
    some x.2 = w[(p x.1).length]? := by
  rw [cons_expansion] at e
  rw [←List.getElem?_append_left (l₂ := r) lt,←e,List.getElem?_append_right (Nat.le_refl _),
    Nat.sub_self]
  rfl

-- In the tie case both copies of the same variable account for all
-- of the added length. This identifies the two tags before cancellation.
theorem tied_tags (perm : (flat (x::u,y::v)).Perm (flat t))
    (h : Holds (x::u,y::v) t p w) (nz : w ≠ [])
    (left : (p x.1).length = w.length) (right : (p y.1).length = w.length) :
    ∃ i, x.1 = .var i ∧ y.1 = .var i ∧ extra p u = 0 ∧ extra p v = 0 := by
  have total := length_balance perm h
  simp only [flat,extra_append,extra] at total
  have pos := List.length_pos_iff.mpr nz
  have uz : extra p u = 0 := by omega
  have vz : extra p v = 0 := by omega
  cases sym : x.1 with
  | con j => rw [sym,h.1.1 j,List.length_nil] at left; omega
  | var i =>
    rw [sym] at left
    have live : p (.var i) ≠ [] := List.length_pos_iff.mp (by omega)
    have cnt := h.1.2 i live
    have none (l : Row) (z : extra p l = 0) : occ i (l.map Prod.fst) = 0 := by
      have le := contribution i p l
      have prod := Nat.eq_zero_of_le_zero (Nat.le_trans le (Nat.le_of_eq z))
      exact (Nat.mul_eq_zero.mp prod).resolve_right (by omega)
    refine ⟨i,rfl,?_,uz,vz⟩
    simp only [twice,flat,List.map_append,List.map_cons,occ_append,occ,
      sym,none u uz,none v vz] at cnt
    by_cases eq : y.1 = .var i
    · exact eq
    · simp [eq] at cnt

private theorem tied (nz : w ≠ []) (nd : (keys (x::u,y::v)).Nodup)
    (perm : (flat (x::u,y::v)).Perm (flat t)) (h : Holds (x::u,y::v) t p w)
    (e : (p x.1).length = (p y.1).length) : (x::u,y::v) = t := by
  have left : expand p (x::u) = w ++ t.1.map Prod.snd := h.2.1
  have right : expand p (y::v) = w ++ t.2.map Prod.snd := h.2.2
  have common : (p x.1).length = w.length := by
    apply Nat.le_antisymm (pad_le perm h _)
    apply Nat.le_of_not_lt
    intro lt
    have a := tag_inside left lt
    rw [e] at a
    have b := tag_inside right (e ▸ lt)
    have ne : x.2 ≠ y.2 := by
      simp only [keys,flat,List.map_append] at nd
      exact (List.nodup_append.mp nd).2.2 _ List.mem_cons_self _ List.mem_cons_self
    exact ne (Option.some.inj (a.trans b.symm))
  obtain ⟨i,xi,yi,zero_u,zero_v⟩ := tied_tags perm h nz common (e.symm.trans common)
  have same : p y.1 = p x.1 := by rw [xi,yi]
  rw [cons_expansion,expand_empty zero_u] at left
  rw [cons_expansion,expand_empty zero_v] at right
  exact reached nd perm (List.append_inj_right left common)
    (List.append_inj_right right (by rw [same,common]))

/-- A solution of the prescribed-endpoint system identifies the target
or gives a strict winner with a pad fitting into the common word. -/
theorem comparison {s t : Pair} {p : Pads} {w : List Nat}
    (nd : (keys s).Nodup) (perm : (flat s).Perm (flat t)) (h : Holds s t p w) :
    s = t ∨ ∃ x y u v, s = (x::u,y::v) ∧
      ((p y.1).length < (p x.1).length ∨ (p x.1).length < (p y.1).length) ∧
      (p x.1).length ≤ w.length ∧ (p y.1).length ≤ w.length := by
  by_cases zero : w = []
  · subst w; exact .inl (empty_target nd perm h)
  obtain ⟨(_|⟨x,u⟩),(_|⟨y,v⟩)⟩ := s
  · have e := h.2.1
    simp [expand,zero] at e
  · have e := h.2.1
    simp [expand,zero] at e
  · have e := h.2.2
    simp [expand,zero] at e
  · by_cases tie : (p x.1).length = (p y.1).length
    · exact .inl (tied zero nd perm h tie)
    exact .inr ⟨x,y,u,v,rfl,by omega,pad_le perm h _,pad_le perm h _⟩

end Qwe.Endpoint
