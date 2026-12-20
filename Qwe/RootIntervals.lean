import Qwe.RootBackward
import Qwe.AssemblyCount

/-! §13.1. Intervals on which the common starting point belongs
to a parallel edge are short, including initial and final intervals. -/
namespace Qwe.Rauzy.Diagram

variable {F : Frame} {m : Place} {s t u w : State} {as : List Act} {K : Nat}

/-- Both occurrences of h lie outside the parallel edges. The separate
root condition follows from any nonempty irreducible path. -/
def CanContract (F : Frame) (s : State) : Prop :=
  ∃ m, Displays F m s ∧ T F (initial m F.root s.1) ≠ B F (initial m F.root s.1)

theorem blocked_marker (no : ¬ CanContract F s) (dis : Displays F m s) :
    T F (Trace.origin F m s) = B F (Trace.origin F m s) :=
  Classical.byContradiction fun ne => no ⟨m,dis,ne⟩

theorem points_length (dis : Displays F m s) :
    F.points.length = 2 * s.1.length := by
  rw [Frame.points,List.length_map,←dis.top.length_eq,gaps_length]

namespace Trace

/-- Starting at the last state, follow the alternating path through
the markers and the fixed terminal M₀, adding two points per move. -/
theorem backward_trace (h : Good F m s)
    (p : Along (fun q => ¬ CanContract F q) s as t) :
    ∃ n seen, Good F n t ∧ Backward F m s n t seen ∧
      seen.length = 2 * as.length + 1 := by
  induction p generalizing m with
  | nil => exact ⟨_,_,h,.init h,rfl⟩
  | @cons s u t a as _ step rest ih =>
    obtain ⟨l,dis,form⟩ := turn_formula h.dis h.v step.1
    have u' : Good F l u := ⟨h.reg,dis,step.valid h.v,step.distinct⟩
    obtain ⟨n,seen,last,tr,len⟩ := ih u'
    exact ⟨_,_,last,tr.prev h u' last form (blocked_marker rest.start dis),
      by simp only [List.length_cons]; omega⟩

end Trace

/-- Each parallel pair contributes two endpoints. Under the root
condition T(*) ≠ B(*) these are exactly the m markers of §13.1. -/
def markerCount (F : Frame) :=
  (F.points.filter (fun x => T F x == B F x)).length / 2

theorem markerCount_le (dis : Displays F m s) :
    markerCount F ≤ s.1.length := by
  have le := List.length_filter_le (fun x => T F x == B F x) F.points
  rw [points_length dis] at le
  unfold markerCount
  omega

/-- Count states, including the first and last. The untraversed
marker at the first state adds the last missing endpoint. -/
theorem blocked_states (p : Along (fun q => ¬CanContract F q) s as t)
    (dis : Displays F m s) (reg : Regular F) (v : Valid s) (ds : Distinct s) :
    as.length + 1 ≤ markerCount F := by
  have h : Trace.Good F m s := ⟨reg,dis,v,ds⟩
  obtain ⟨_,seen,_,tr,len⟩ := Trace.backward_trace h p
  let z := Trace.origin F m s
  have gap : T F z = B F z := blocked_marker p.start dis
  have nd : (T F z :: seen).Nodup := List.nodup_cons.mpr ⟨tr.openEnd,tr.segment.nd⟩
  have sub : T F z :: seen ⊆ F.points.filter (fun x => T F x == B F x) := by
    intro x hx
    rw [List.mem_filter,beq_iff_eq]
    rcases List.mem_cons.mp hx with rfl|hx
    · have g : T F (T F z) = z := (h.gap_closed false h.origin_mem).2.2
      have a : B F (B F z) = z := (h.gap_closed true h.origin_mem).2.2
      exact ⟨(h.gap_closed false h.origin_mem).1,by rw [g,gap,a]⟩
    · refine ⟨tr.segment.sub hx,?_⟩
      by_cases e : x = z
      · exact e.symm ▸ gap
      · exact tr.marked x hx e
  have le := nd.length_le_of_subset sub
  rw [List.length_cons,len] at le
  unfold markerCount
  omega

theorem blocked_length (p : Along (fun q => ¬CanContract F q) s as t)
    (dis : Displays F m s) (reg : Regular F) (v : Valid s) (ds : Distinct s) :
    as.length < s.1.length :=
  Nat.le_trans (blocked_states p dis reg v ds) (markerCount_le dis)

private theorem left_cost
    (h : s = u ∨ ∃ y vs a,
      Along (fun q => Region s q ∧ ¬CanContract F q) s vs y ∧ Move y a u)
    (dis : Displays F m s) (reg : Regular F) (v : Valid s) (ds : Distinct s) :
    Cost s.1.length s u := by
  rcases h with rfl | ⟨y,vs,a,p,last⟩
  · exact (Assembly.zero _).mono (Nat.zero_le _)
  · have cap := blocked_length (p.imp fun _ h => h.2) dis reg v ds
    exact ((Cost.of_path p.path).trans (Assembly.single last)).mono
      (Nat.lt_of_le_of_lt (runs_le_length vs) cap)

private theorem right_cost
    (h : w = t ∨ ∃ y a vs, Move w a y ∧
      Along (fun q => Region s q ∧ ¬CanContract F q) y vs t)
    (dis : Displays F m s) (reg : Regular F) : Cost s.1.length w t := by
  rcases h with rfl|⟨y,a,vs,first,p⟩
  · exact (Assembly.zero _).mono (Nat.zero_le _)
  · obtain ⟨⟨v,ds,_⟩,eq,link⟩ := p.start.1
    obtain ⟨n,out⟩ := link.fixed dis
    have cap := blocked_length (p.imp fun _ h => h.2) out reg v ds
    have le := runs_le_length vs
    exact ((Assembly.single first).trans (Cost.of_path p.path)).mono (by omega)

/-- Only paths beginning and ending at states which allow contraction
are needed. The original prefix and suffix together cost at most 2n runs. -/
theorem trim_cost (dis : Displays F m s) (reg : Regular F) (v : Valid s)
    (ds : Distinct s) (p : Path s as t) (it : Irred t)
    (core : ∀ {u w : State} {bs : List Act}, Valid u → Distinct u → Irred w →
      Path u bs w → u.1.length = s.1.length → Linked s u →
      CanContract F u → CanContract F w → Cost K u w) :
    Cost (K + 2 * s.1.length) s t := by
  have region := Assembly.regionPath p v ds it (.refl s) rfl
  rcases region.firstState (CanContract F) with bad|⟨u,_,start,tail,_,pre⟩
  · have cap := blocked_length (bad.imp fun _ h => h.2) dis reg v ds
    have le := runs_le_length as
    exact (Cost.of_path p).mono (by omega)
  rcases tail.lastState (CanContract F) with bad|⟨w,_,last,mid,post⟩
  · exact False.elim (bad.start.2 start)
  obtain ⟨⟨vu,du,_⟩,len,link⟩ := mid.start
  have left := left_cost pre dis reg v ds
  have right := right_cost post dis reg
  have middle := core vu du mid.last.1.2.2 mid.path len link start last
  exact ((left.trans middle).trans right).mono (by omega)

end Qwe.Rauzy.Diagram
