import Qwe.RootTrace

/-! §13.1. Read the path backwards using the fixed matching of the
terminal state. At ordinary points away from its two tips and common
start, either auxiliary matching records exactly M₀. -/
namespace Qwe.Rauzy.Diagram.Trace

variable {F : Frame} {m n l : Place} {s t u : State} {K : List Point}
  {x y z : Point} {b : Bool}

/-- The current state is (m,s), the terminal state is (n,t). The list
K begins at the current common start and ends at the terminal one.
Outside its visited vertices and the three distinguished endpoints,
neither of the current auxiliary matchings has changed from M₀. -/
structure Backward (F : Frame) (m : Place) (s : State) (n : Place) (t : State)
    (K : List Point) : Prop where
  segment : Segment F n t (origin F m s) K
  openEnd : T F (origin F m s) ∉ K
  marked : ∀ x ∈ K, x ≠ origin F m s → T F x = B F x
  same : ∀ x ∈ F.points, x ∉ K → x ≠ F.root → (∀ j, x ≠ tip F n t j) →
    ∀ j, A F m s j x = A F n t false x

theorem Backward.init (h : Good F m s) :
    Backward F m s m s [origin F m s] := by
  refine ⟨Trace.init h,?_,?_,?_⟩
  · exact fun hit => (h.gap_closed false h.origin_mem).2.1 (List.mem_singleton.mp hit)
  · exact fun _ hit ne => False.elim (ne (List.mem_singleton.mp hit))
  · intro x hx fresh off free j
    cases j
    · rfl
    · exact h.agree false hx off (fun e => fresh (List.mem_singleton.mpr e)) free

/-- The gap partner is not a terminal head finish. Otherwise it
would close a circuit avoiding the root, using a single auxiliary
matching and its opposite gap matching. -/
theorem Backward.no_tip (tr : Backward F m s n t K) (h : Good F n t)
    (gap : ∀ j, G F j y = origin F m s) (j : Bool) : y ≠ tip F n t j := by
  intro eq
  have edge := gap (!j)
  rw [eq] at edge
  exact tr.segment.fresh h (!j) (by simpa using edge) tr.segment.first

private theorem cross_gap (a : Good F l u) (h : Good F m s)
    (f : Formula F l m u b s) (par : T F (origin F m s) = B F (origin F m s)) :
    ∀ j, G F j (tip F l u (!b)) = origin F m s := by
  have step : G F (!b) (tip F l u (!b)) = origin F m s :=
    (f.cross a.dis a.reg).1.trans (Trace.first h.dis _)
  have back : G F (!b) (origin F m s) = tip F l u (!b) := by
    rw [←step]
    exact (a.gap_closed _ (a.tip_mem _)).2.2
  intro j
  have to : G F j (origin F m s) = tip F l u (!b) := by
    rw [←back]
    cases b <;> cases j
    · exact par
    · rfl
    · rfl
    · exact par.symm
  rw [←to]
  exact (h.gap_closed j h.origin_mem).2.2

/-- Going back one step follows a marker, then the mate of its
far endpoint in the *terminal* partial matching. Both are fresh. -/
theorem Backward.prev (tr : Backward F m s n t K)
    (a : Good F l u) (h : Good F m s) (last : Good F n t)
    (f : Formula F l m u b s) (par : T F (origin F m s) = B F (origin F m s)) :
    Backward F l u n t (origin F l u :: tip F l u (!b) :: K) := by
  let p := tip F l u (!b)
  let q := origin F l u
  let J := q :: p :: K
  have pm : p ∈ F.points := a.tip_mem _
  have qm : q ∈ F.points := a.origin_mem
  have pn : p ≠ F.root := a.tip_ne _
  have qn : q ≠ F.root := a.orig_ne
  have qp : q ≠ p := (a.tip_ne_origin _).symm
  have turn := cross_gap a h f par
  have g : ∀ j, G F j p = origin F m s := turn
  have rev (j) : G F j (origin F m s) = p := by
    rw [←g j]
    exact (a.gap_closed j pm).2.2
  have mark : T F p = B F p := (g false).trans (g true).symm
  have free := tr.no_tip last g
  have fresh : p ∉ K := (show T F (origin F m s) = p from rev false) ▸ tr.openEnd
  have aux : A F m s b = A F l u b := congrArg partner f.fixed
  have mate : A F n t false p = q := by
    rw [←tr.same p pm fresh pn free b,aux]
    exact (a.aux b).get ((a.aux b).paired (a.head_member b)).2
  have mate' : A F n t false q = p := by
    rw [←mate]; exact (last.aux_closed false pm).2.2
  have notEnd : q ≠ origin F n t := by
    intro eq
    rw [eq,last.other] at mate'
    exact free _ mate'.symm
  have new : q ∉ K := fun hit => fresh (mate' ▸ tr.segment.aux q hit notEnd false)
  have tipFree : ∀ j, q ≠ tip F n t j := by
    intro j e
    cases j
    · rw [←last.own false] at e
      have rt : F.root ∈ F.points :=
        (last.aux false).support.mem_iff.mp List.mem_cons_self
      rw [e,(last.aux_closed false rt).2.2] at mate'
      exact pn mate'.symm
    · rw [show tip F n t true = A F n t false (origin F n t) from (last.other false).symm] at e
      rw [e,(last.aux_closed false last.origin_mem).2.2] at mate'
      exact fresh (mate' ▸ tr.segment.last)
  have fixed (j) : A F n t j p = q := by
    cases j
    · exact mate
    · exact (last.agree false pm pn (fun e => fresh (e ▸ tr.segment.last)) free).trans mate
  have reverse (j) : A F n t j q = p := by
    rw [←fixed j]; exact (last.aux_closed j pm).2.2
  have old : K ⊆ J := fun _ e => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ e)
  have edge (x) (hx : x ∈ p :: K) (j) : G F j x ∈ p :: K := by
    rcases List.mem_cons.mp hx with rfl|mem
    · rw [g]; exact List.mem_cons_of_mem _ tr.segment.first
    by_cases e : x = origin F m s
    · rw [e,rev]; exact List.mem_cons_self
    exact List.mem_cons_of_mem _ (tr.segment.gap _ mem e j)
  refine ⟨⟨List.nodup_cons.mpr ⟨(show q ∉ p::K from by simp [qp,new]),List.nodup_cons.mpr ⟨fresh,tr.segment.nd⟩⟩,
    ?_,List.mem_cons_self,old tr.segment.last,?_,?_,?_,?_⟩,?_,?_,?_⟩
  · intro x hx
    rcases List.mem_cons.mp hx with rfl|hx
    · exact qm
    rcases List.mem_cons.mp hx with rfl|hx
    · exact pm
    exact tr.segment.sub hx
  · change F.root ∉ q :: p :: K
    simp [qn.symm,pn.symm,tr.segment.root]
  · intro j
    change tip F n t j ∉ q :: p :: K
    simp [Ne.symm (tipFree j),Ne.symm (free j),tr.segment.tips]
  · intro x hx ne j
    exact List.mem_cons_of_mem _ (edge _ ((List.mem_cons.mp hx).resolve_left ne) j)
  · intro x hx ne j
    change x ∈ q :: p :: K at hx
    rcases List.mem_cons.mp hx with rfl|hx
    · rw [reverse]; exact List.mem_cons_of_mem _ List.mem_cons_self
    rcases List.mem_cons.mp hx with rfl|hx
    · rw [fixed]; exact List.mem_cons_self
    exact old (tr.segment.aux _ hx ne j)
  · intro x
    have c := a.gap_closed false qm
    have e := edge _ ((List.mem_cons.mp x).resolve_left c.2.1) false
    exact (show q ∉ p :: K from by simp [qp,new]) (c.2.2 ▸ e)
  · intro x hx ne
    rcases List.mem_cons.mp ((List.mem_cons.mp hx).resolve_left ne) with rfl|hx
    · exact mark
    by_cases e : x = origin F m s
    · exact e.symm ▸ par
    exact tr.marked x hx e
  · intro x hx off nz away j
    have inOld : x ∉ K := fun hit => off (old hit)
    have stayed : A F l u b x = A F n t false x := by
      rw [←aux]; exact tr.same _ hx inOld nz away b
    by_cases eq : j = b
    · exact eq ▸ stayed
    have opp : j = !b := by cases b <;> cases j <;> first | rfl | contradiction
    rw [opp,a.agree b hx nz (fun e => off (List.mem_cons.mpr (.inl e))) _]
    · exact stayed
    intro i same
    by_cases ib : i = b
    · subst i
      have rt : F.root ∈ F.points :=
        (last.aux false).support.mem_iff.mp List.mem_cons_self
      have contradiction : A F n t false x = F.root := by
        rw [←stayed,same,←a.own b]; exact (a.aux_closed b rt).2.2
      apply away false
      rw [←last.own false,←contradiction]
      exact (last.aux_closed false hx).2.2.symm
    have ib' : i = !b := by cases b <;> cases i <;> first | rfl | contradiction
    rw [ib'] at same
    exact off (List.mem_cons_of_mem _ (List.mem_cons.mpr (.inl same)))

end Qwe.Rauzy.Diagram.Trace
