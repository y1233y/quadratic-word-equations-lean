import Qwe.Lift

/-! Lemma 15, preservation of irreducibility in a projection lift.
A common prefix of the expanded target must include all retained names
because the projected target is irreducible. It therefore reaches the
last relocated retained occurrence, so its suffix has not changed. -/
namespace Qwe.Rauzy
namespace Lift

variable {d : Expansion} {u v w : Row} {k : Nat}

private theorem retain_sublist (d : Expansion) (u : Row) :
    (names u).Sublist (names (expandRow d u)) := by
  induction u with
  | nil => exact .refl _
  | cons x u ih =>
    simp only [names,expandRow_cons,enlarge,List.cons_append,List.map_cons,List.map_append]
    exact .cons_cons _ (ih.trans (List.sublist_append_right _ _))

theorem retain_filter {ns : List Nat} (nd : (names (expandRow d u)).Nodup)
    (pr : (names u).Perm ns) :
    (names (expandRow d u)).filter (fun i => decide (i ∈ ns)) = names u := by
  let f := fun i => decide (i ∈ ns)
  have sub := (retain_sublist d u).filter f
  rw [List.filter_eq_self.mpr (show ∀ i ∈ names u, f i = true from
    fun _ m => decide_eq_true (pr.mem_iff.mp m))] at sub
  exact (sub.eq_of_length_le (List.Nodup.length_le_of_subset (List.Pairwise.filter f nd)
    (fun _ m => pr.mem_iff.mpr (of_decide_eq_true (List.mem_filter.mp m).2)))).symm

private theorem filter_take (f : Nat → Bool) (l : List Nat) (k : Nat) :
    (l.filter f).take ((l.take k).filter f).length = (l.take k).filter f := by
  have eq : l.filter f = (l.take k).filter f ++ (l.drop k).filter f := by
    rw [← List.filter_append,List.take_append_drop]
  rw [eq,List.take_left]

/-- A nonempty common prefix of expanded rows includes all retained
names if the two projected rows have no proper common prefix. -/
theorem all_retained (perm : (names u).Perm (names v))
    (nd : Valid (expandRow d u,expandRow d v)) (small : Irred (u,v)) (pos : 0 < k)
    (same : ((names (expandRow d u)).take k).Perm ((names (expandRow d v)).take k)) :
    names v ⊆ (names (expandRow d v)).take k := by
  cases u with
  | nil =>
    have e : names v = [] := perm.nil_eq.symm
    rw [e]
    simp
  | cons x u =>
    let f := fun i => decide (i ∈ names (x::u))
    let l := names (expandRow d (x::u))
    let r := names (expandRow d v)
    let j := ((l.take k).filter f).length
    have tl : l.filter f = names (x::u) := retain_filter nd.1 .rfl
    have tr : r.filter f = names v := retain_filter (nd.2.nodup nd.1) perm.symm
    have jl : 0 < j := by
      have h : x.name ∈ (l.take k).filter f := by
        apply List.mem_filter.mpr
        constructor
        · cases k with
          | zero => cases pos
          | succ k => exact List.mem_cons_self ..
        · exact decide_eq_true (List.mem_cons_self ..)
      exact List.length_pos_iff.mpr (List.ne_nil_of_mem h)
    have c := same.filter f
    have pr : ((names (x::u)).take j).Perm ((names v).take j) := by
      rw [← tl,← tr,show j = ((l.take k).filter f).length from rfl,filter_take,
        show ((l.take k).filter f).length = ((r.take k).filter f).length from c.length_eq,filter_take]
      exact c
    have bound : (names v).length ≤ j := by
      rw [← perm.length_eq,names,List.length_map]
      exact Nat.le_of_not_gt (fun h => small j jl h pr)
    have eq : (r.take k).filter f = names v := by
      rw [← filter_take, tr]
      apply List.take_of_length_le
      exact Nat.le_trans bound (Nat.le_of_eq c.length_eq)
    exact fun _ m => (List.mem_filter.mp (eq ▸ m : _ ∈ (r.take k).filter f)).1


/-- The unchanged suffix starts immediately after a retained name in
the new row, the winner for a positive move and the loser for a negative move. -/
private theorem untouched (d : Expansion) (h : Win u v w) :
    ∃ (a b c : List Nat) (i : Nat), i ∈ names w ∧
      names (expandRow d v) = a ++ c ∧ names (expandRow d w) = (b ++ [i]) ++ c := by
  cases h with
  | @pos x y g r p q diff =>
    refine ⟨names (enlarge d y) ++ names (expandRow d p) ++ [x.name],
      names (expandRow d p) ++ names (enlarge d y),
      names (d.fill g).hidden ++ names (expandRow d q),x.name,?_,?_,?_⟩ <;>
      simp [names,enlarge]
  | @neg x y g r p q diff =>
    refine ⟨names (enlarge d y) ++ names (expandRow d p) ++ [x.name],
      names (expandRow d p) ++ [x.name] ++ names (d.fill (Signed.bar y.gap)).hidden,
      names (d.fill g).hidden ++ names (expandRow d q),y.name,?_,?_,?_⟩ <;>
      simp [names,enlarge]

private theorem through {a b c : List Nat} {i : Nat}
    (perm : (a ++ c).Perm ((b ++ [i]) ++ c)) (nd : ((b ++ [i]) ++ c).Nodup)
    (contains : i ∈ ((b ++ [i]) ++ c).take k) :
    ((a ++ c).take k).Perm (((b ++ [i]) ++ c).take k) := by
  have enough : b.length < k := by
    apply Nat.lt_of_not_ge
    intro le
    simp only [List.append_assoc,List.singleton_append] at nd contains
    rw [List.take_append_of_le_length le] at contains
    exact (List.nodup_append.mp nd).2.2 _ (List.take_subset _ _ contains)
      i (List.mem_cons_self ..) rfl
  have len : a.length = (b ++ [i]).length := by
    simpa only [List.length_append,Nat.add_right_cancel_iff] using perm.length_eq
  have hb : (b ++ [i]).length ≤ k := by simp; omega
  have ha : a.length ≤ k := Nat.le_trans (Nat.le_of_eq len) hb
  apply perm.take
  rw [List.drop_append,List.drop_append,List.drop_eq_nil_of_le hb,List.drop_eq_nil_of_le ha,len]

private theorem win_irred (h : Win u v w) (perm : (names u).Perm (names w))
    (valid : Valid (expandRow d u,expandRow d w)) (small : Irred (u,w))
    (start : Irred (expandRow d u,expandRow d v))
    (order : (names (expandRow d v)).Perm (names (expandRow d w))) :
    Irred (expandRow d u,expandRow d w) := by
  intro k pos proper same
  apply start k pos proper
  apply List.Perm.trans same
  have all := all_retained perm valid small pos same
  obtain ⟨a,b,c,i,m,e,f⟩ := untouched d h
  have inside := all m
  have nd : (names (expandRow d w)).Nodup := valid.2.nodup valid.1
  rw [e,f] at order
  rw [f] at inside nd
  change ((names (expandRow d w)).take k).Perm ((names (expandRow d v)).take k)
  rw [e,f]
  exact (through order nd inside).symm

private theorem symmetric {s : State} (v : Valid s) (i : Irred s) : Irred s.swap := by
  have len : s.1.length = s.2.length := by simpa [names] using v.2.length_eq
  exact fun k hk le eq => i k hk (len ▸ le) eq.symm


end Lift

variable {d : Expansion} {s t : State} {a : Act} {as : List Act}

theorem Move.expand_irred (m : Move s a t) (v : Valid s)
    (big : Valid (expandState d s)) (initial : Irred (expandState d s)) (small : Irred t) :
    Irred (expandState d t) := by
  obtain ⟨_,_,_,_,p,_⟩ := Lift.move d m big
  have final := p.valid big
  have proj := m.valid v
  rcases a with ⟨b,e⟩
  have turn : Turn s b t := m.1
  cases turn with
  | top h _ => exact Lift.win_irred (d := d) h proj.2 final small initial p.order.2
  | bottom h _ =>
    have rev := Lift.win_irred (d := d) h proj.2.symm
      ⟨final.2.nodup final.1,final.2.symm⟩
      (Lift.symmetric proj small) (Lift.symmetric big initial) p.order.1
    exact Lift.symmetric ⟨final.2.nodup final.1,final.2.symm⟩ rev

theorem Path.expand_irred (p : Path s as t) (v : Valid s)
    (big : Valid (expandState d s)) (initial : Irred (expandState d s)) (small : Irred t) :
    Irred (expandState d t) := by
  induction p with
  | nil => exact initial
  | cons m p ih =>
    obtain ⟨_,_,_,_,q,_⟩ := Lift.move d m big
    exact ih (m.valid v) (q.valid big)
      (m.expand_irred v big initial (p.irred (m.valid v) small)) small

/-- Lemmas 14–15. The lifted path preserves runs, and every intermediate
state, including one with a temporarily exposed removed head, is irreducible. -/
theorem Path.lift_irred (p : Path s as t) (v : Valid s)
    (big : Valid (expandState d s)) (initial : Irred (expandState d s)) (small : Irred t) :
    ∃ bs, Path (expandState d s) bs (expandState d t) ∧ runs bs = runs as ∧
      Stretches (expandState d s).1.length (as.map Prod.fst) (bs.map Prod.fst) ∧
      ∀ u l r, bs = l ++ r → Path (expandState d s) l u →
        Path u r (expandState d t) → Irred u := by
  obtain ⟨bs,q,h⟩ := p.lift_stretches d big
  exact ⟨bs,q,h.runs_eq,h,fun _ _ _ _ a b =>
    b.irred (a.valid big) (p.expand_irred v big initial small)⟩

end Qwe.Rauzy
