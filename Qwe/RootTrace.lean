import Qwe.RootAux

/-! §13.1. A non-repeating alternating path along parallel gaps.
We maintain its vertex set K while reading the moves forwards. Except
at its first vertex z the set is closed under both gap matchings. Except
at its last vertex h it is closed under both auxiliary matchings. -/
namespace Qwe.Rauzy.Diagram.Trace

variable {F : Frame} {m n : Place} {s t : State} {b : Bool}
  {K : List Point} {z p y : Point}

structure Segment (F : Frame) (m : Place) (s : State) (z : Point) (K : List Point) : Prop where
  nd : K.Nodup
  sub : K ⊆ F.points
  first : z ∈ K
  last : origin F m s ∈ K
  root : F.root ∉ K
  tips : ∀ j, tip F m s j ∉ K
  gap : ∀ x ∈ K, x ≠ z → ∀ j, G F j x ∈ K
  aux : ∀ x ∈ K, x ≠ origin F m s → ∀ j, A F m s j x ∈ K

theorem init (h : Good F m s) : Segment F m s (origin F m s) [origin F m s] := by
  refine ⟨by simp,by simpa using h.origin_mem,List.mem_cons_self,List.mem_cons_self,
    fun mem => h.orig_ne (List.mem_singleton.mp mem).symm,
    fun j mem => h.tip_ne_origin j (List.mem_singleton.mp mem),?_,?_⟩ <;>
    exact fun x hx ne => False.elim (ne (List.mem_singleton.mp hx))

/-- A parallel gap cannot close a circuit missing the root. -/
theorem Segment.fresh (trace : Segment F m s z K) (h : Good F m s)
    (b : Bool) (eq : G F b (tip F m s (!b)) = y) : y ∉ K := by
  let p := tip F m s (!b)
  have back : G F b y = p := by
    rw [← eq]
    exact (h.gap_closed b (h.tip_mem (!b))).2.2
  intro mem
  have start : y = z := by
    by_cases same : y = z
    · exact same
    · exact False.elim (trace.tips (!b) (show p ∈ K from by rw [←back]; exact trace.gap y mem same b))
  have aux : A F m s b p = origin F m s := by
    unfold p
    rw [← h.other b]
    exact (h.aux_closed b h.origin_mem).2.2
  refine h.no_trap b (fun x => x ∈ p :: K) ?_ ?_
    (by simp [p,trace.root,Ne.symm (h.tip_ne (!b))]) (List.mem_cons_of_mem _ trace.last)
  · intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact List.mem_cons_of_mem _ (eq.symm ▸ mem)
    · by_cases atStart : x = y
      · rw [atStart,back]; exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (trace.gap x hx (by rwa [←start]) b)
  · intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · rw [aux]
      exact List.mem_cons_of_mem _ trace.last
    · by_cases last : x = origin F m s
      · rw [last,h.other]
        exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (trace.aux x hx last b)

/-- The winning row's auxiliary matching stays fixed. It includes the
old loser as soon as we adjoin the old losing end. -/
theorem Segment.fix (trace : Segment F m s z K) (h : Good F m s)
    (b : Bool) (x : Point) (hx : x ∈ tip F m s (!b) :: K) :
    A F m s b x ∈ tip F m s (!b) :: K := by
  rcases List.mem_cons.mp hx with rfl | hx
  · rw [← h.other b,(h.aux_closed b h.origin_mem).2.2]
    exact List.mem_cons_of_mem _ trace.last
  · by_cases last : x = origin F m s
    · rw [last,h.other]
      exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (trace.aux x hx last b)

theorem Segment.extend (trace : Segment F m s z K) (h : Good F m s)
    (next : Good F n t) (b : Bool)
    (gap : ∀ j, G F j (tip F m s (!b)) = origin F n t)
    (fixed : A F n t b = A F m s b) :
    Segment F n t z (origin F n t :: tip F m s (!b) :: K) := by
  let J := tip F m s (!b) :: K
  have fresh : origin F n t ∉ K := trace.fresh h b (gap b)
  have different : origin F n t ≠ tip F m s (!b) := by
    rw [← gap b]
    exact (h.gap_closed b (h.tip_mem (!b))).2.1
  have outside : origin F n t ∉ J := by simp [J,different,fresh]
  have fixedJ : ∀ x ∈ J, A F n t b x ∈ J := by
    rw [fixed]
    exact trace.fix h b
  have off : F.root ∉ J := by simp [J,trace.root,Ne.symm (h.tip_ne (!b))]
  have disjoint : ∀ j, tip F n t j ∉ J := by
    intro j mem
    by_cases eq : j = b
    · subst j
      have a := fixedJ _ mem
      rw [←next.own b,(next.aux_closed b ((next.aux b).support.mem_iff.mp List.mem_cons_self)).2.2] at a
      exact off a
    · have other : j = !b := by cases b <;> cases j <;> first | rfl | contradiction
      subst j
      have a := fixedJ _ mem
      rw [←next.other b,(next.aux_closed b next.origin_mem).2.2] at a
      exact outside a

  have sub : J ⊆ F.points := by
    intro x hx
    rcases List.mem_cons.mp hx with rfl|hx
    · exact h.tip_mem _
    · exact trace.sub hx
  refine ⟨List.nodup_cons.mpr ⟨outside,List.nodup_cons.mpr ⟨trace.tips _,trace.nd⟩⟩,
    ?_,List.mem_cons_of_mem _ (List.mem_cons_of_mem _ trace.first),List.mem_cons_self,
    fun mem => off ((List.mem_cons.mp mem).resolve_left next.orig_ne.symm),
    fun j mem => disjoint j ((List.mem_cons.mp mem).resolve_left (next.tip_ne_origin j)),?_,?_⟩
  · intro x hx
    rcases List.mem_cons.mp hx with rfl|hx
    · exact next.origin_mem
    · exact sub hx
  · intro x hx nz j
    rcases List.mem_cons.mp hx with rfl|hx
    · have back : G F j (origin F n t) = tip F m s (!b) := by
        rw [←gap j]
        exact (h.gap_closed j (h.tip_mem _)).2.2
      exact List.mem_cons_of_mem _ (List.mem_cons.mpr (.inl back))
    rcases List.mem_cons.mp hx with rfl|hx
    · exact List.mem_cons.mpr (.inl (gap j))
    · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (trace.gap x hx nz j))
  · intro x hx nlast j
    have member := (List.mem_cons.mp hx).resolve_left nlast
    apply List.mem_cons_of_mem
    by_cases eq : j = b
    · subst j
      exact fixedJ x member
    · have other : j = !b := by cases b <;> cases j <;> first | rfl | contradiction
      rw [other,next.agree b (sub member) (fun he => off (he ▸ member)) nlast
        (fun i he => disjoint i (he ▸ member))]
      exact fixedJ _ member

theorem Segment.move (trace : Segment F m s z K) (h : Good F m s)
    (next : Good F n t) (f : Formula F m n s b t)
    (marker : T F (origin F n t) = B F (origin F n t)) :
    Segment F n t z (origin F n t :: tip F m s (!b) :: K) := by
  refine trace.extend h next b ?_ (congrArg partner f.fixed)
  have step : G F (!b) (tip F m s (!b)) = origin F n t :=
    (f.cross h.dis h.reg).1.trans (Trace.first next.dis _)
  have back : G F (!b) (origin F n t) = tip F m s (!b) := by
    rw [←step]
    exact (h.gap_closed _ (h.tip_mem _)).2.2
  intro j
  have to : G F j (origin F n t) = tip F m s (!b) := by
    rw [←back]
    cases b <;> cases j
    · exact marker
    · rfl
    · rfl
    · exact marker.symm
  rw [← to]
  exact (next.gap_closed j next.origin_mem).2.2

end Qwe.Rauzy.Diagram.Trace
