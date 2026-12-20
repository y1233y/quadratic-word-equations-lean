import Qwe.RootPlace
import Qwe.ShuffleInterval

/-! A marker can be read directly from the losing gap. Its two orientations
give the same test. The point reached by the losing gap is the new origin. -/
namespace Qwe.Rauzy.Diagram

variable {F : Frame} {m n : Place} {s t : State} {j : Bool}
  {x y : Point} {g : Signed.Row} {a : Act} {as : List Act}

def marker (F : Frame) : Shuffle.Marker :=
  fun b g => ∃ x y, (x,y,g) ∈ F.row b ∧ T F y = B F y

theorem marker_target (idx : Indexed F) (h : (x,y,g) ∈ F.row j) :
    marker F j g ↔ T F y = B F y := by
  constructor
  · rintro ⟨u,v,mem,par⟩
    rw [(idx.arc h mem).2]
    exact par
  · exact fun par => ⟨x,y,h,par⟩

private theorem parallel_iff (d : Displays F m s) (r : Regular F)
    (h : (x,y,g) ∈ F.row j) : T F x = B F x ↔ T F y = B F y := by
  have p := Marked.Count.partners d r h
  simpa [Marked.freePoint] using congrArg (fun b => b = false) p

theorem marker_source (idx : Indexed F) (d : Displays F m s) (r : Regular F)
    (h : (x,y,g) ∈ F.row j) : marker F j g ↔ T F x = B F x :=
  (marker_target idx h).trans (parallel_iff d r h).symm

theorem marker_bar (d : Displays F m s) (r : Regular F) :
    marker F j (Signed.bar g) ↔ marker F j g := by
  constructor
  · rintro ⟨x,y,h,e⟩
    exact ⟨y,x,by simpa [Signed.bar_bar] using d.reverse h,(parallel_iff d r h).mpr e⟩
  · rintro ⟨x,y,h,e⟩
    exact ⟨y,x,d.reverse h,(parallel_iff d r h).mpr e⟩

private theorem cell_arc {c : Cell} {u : Row} (m : Place) (z : Point) (h : c ∈ u) :
    ∃ q, (exit m c,q,c.gap) ∈ gaps m z u := by
  induction u with
  | nil => contradiction
  | cons x u ih =>
    rcases List.mem_cons.mp h with rfl | mem
    · exact ⟨initial m z u,by simp [gaps,both]⟩
    obtain ⟨q,e⟩ := ih mem
    exact ⟨q,List.mem_append_right _ e⟩

theorem marker_cell (idx : Indexed F) (d : Displays F m s) (r : Regular F)
    {c : Cell} (h : c ∈ side s j) : marker F j c.gap ↔ T F (exit m c) = B F (exit m c) := by
  obtain ⟨_,e⟩ := cell_arc m F.root h
  exact marker_source idx d r ((d.row j).mem_iff.mp e)

/-- A move is a marker crossing exactly when its target cannot be contracted. -/
theorem across_iff (idx : Indexed F) (d : Displays F m s) (v : Valid s)
    (h : Move s a t) : Shuffle.Across (marker F) s a.1 ↔ ¬ CanContract F t := by
  obtain ⟨n,e,f⟩ := turn_formula d v h.1
  obtain ⟨c,u,hc,hg⟩ := f.gap
  have eq : (if a.1 then s.1 else s.2) = c::u := by
    rw [← hc]
    cases a.1 <;> rfl
  rw [idx.contract_iff e (h.valid v) h.distinct,Classical.not_not,
    ← Trace.first e (!a.1),← marker_target idx hg]
  constructor
  · rintro ⟨y,w,hy,z⟩
    rw [(List.cons.inj (eq.symm.trans hy)).1]
    exact z
  · exact fun z => ⟨c,u,eq,z⟩

theorem interval_contract (idx : Indexed F) (d : Displays F m s) (v : Valid s)
    (step : Shuffle.Interval (marker F) s as a t) : CanContract F t := by
  obtain ⟨_,before,stop,last⟩ := step
  obtain ⟨_,dis,_⟩ := path_formula d v before.path
  exact Classical.byContradiction (fun h =>
    stop ((across_iff idx dis (before.path.valid v) last).mpr h))

private theorem before_trace
    (idx : Indexed F) (h : Trace.Good F m s)
    (p : Shuffle.Before (marker F) s as t) :
    ∃ n seen, Trace.Good F n t ∧ Trace.Backward F m s n t seen ∧
      seen.length = 2 * as.length + 1 := by
  induction p generalizing m with
  | nil => exact ⟨_,_,h,.init h,rfl⟩
  | @cons s u t a as cross step _ ih =>
    obtain ⟨l,dis,form⟩ := turn_formula h.dis h.v step.1
    have u' : Trace.Good F l u := ⟨h.reg,dis,step.valid h.v,step.distinct⟩
    have bad := (across_iff idx h.dis h.v step).mp cross
    obtain ⟨n,seen,last,tr,len⟩ := ih u'
    exact ⟨_,_,last,tr.prev h u' last form (blocked_marker bad dis),
      by simp only [List.length_cons]; omega⟩

theorem before_length (idx : Indexed F) (d : Displays F m s) (r : Regular F)
    (v : Valid s) (ds : Distinct s) (p : Shuffle.Before (marker F) s as t) :
    as.length < s.1.length := by
  have h : Trace.Good F m s := ⟨r,d,v,ds⟩
  obtain ⟨_,_,_,tr,len⟩ := before_trace idx h p
  have le := tr.segment.nd.length_le_of_subset tr.segment.sub
  rw [points_length d] at le
  omega

theorem interval_length (idx : Indexed F) (d : Displays F m s) (r : Regular F)
    (v : Valid s) (ds : Distinct s) (p : Shuffle.Interval (marker F) s as a t) :
    (as ++ [a]).length ≤ s.1.length := by
  obtain ⟨_,q,_,_⟩ := p
  simpa using (show as.length + 1 ≤ s.1.length from before_length idx d r v ds q)

theorem first_interval (idx : Indexed F) (d : Displays F m s) (v : Valid s)
    (p : Path s as t) (last : CanContract F t) :
    (s = t ∧ as = []) ∨ ∃ u bs a cs, as = bs ++ a :: cs ∧
      Shuffle.Interval (marker F) s bs a u ∧ CanContract F u ∧ Path u cs t := by
  induction p generalizing m with
  | nil => exact .inl ⟨rfl,rfl⟩
  | @cons s u t a as h p ih =>
    right
    by_cases ok : CanContract F u
    · exact ⟨u,[],a,as,rfl,⟨s,.nil s,fun c => (across_iff idx d v h).mp c ok,h⟩,ok,p⟩
    obtain ⟨_,e,_⟩ := turn_formula d v h.1
    rcases ih e (h.valid v) last with ⟨rfl,_⟩ | ⟨w,bs,b,cs,rfl,⟨z,q,stop,k⟩,good,tail⟩
    · exact False.elim (ok last)
    exact ⟨w,a::bs,b,cs,rfl,⟨z,.cons ((across_iff idx d v h).mpr ok) h q,stop,k⟩,good,tail⟩

/-- Recurse by entire shuffle intervals, retaining the original action list. -/
theorem interval_induction {s : State} {as : List Act} {P : State → List Act → Prop}
    (idx : Indexed F) (v : Valid s) (ds : Distinct s)
    (p : Path s as t) (first : CanContract F s) (last : CanContract F t)
    (nil : P t [])
    (cons : ∀ {u w : State} {bs cs : List Act} {a : Act}, Valid u → Distinct u →
      CanContract F u → CanContract F w → Shuffle.Interval (marker F) u bs a w →
      Path w cs t → P w cs → P u (bs ++ a :: cs)) : P s as := by
  have ⟨m,d,_⟩ := first
  rcases first_interval idx d v p last with ⟨rfl,rfl⟩ | ⟨w,bs,a,cs,rfl,q,ok,tail⟩
  · exact nil
  have dw : Distinct w := by obtain ⟨_,_,_,k⟩ := q; exact k.distinct
  exact cons v ds first ok q tail (interval_induction idx (q.path.valid v) dw tail ok last nil cons)
termination_by as.length
decreasing_by subst_vars; simp; omega

end Qwe.Rauzy.Diagram
