import Qwe.MatchingInitial
import Qwe.MatchingTransport
import Qwe.MatchingPerfect
import Qwe.MatchingBlocked
import Qwe.MatchingCycle

/-!
# The move formula of §6.1, Lemma 13

The fixed frame consists of the two directed lists of gap labels,
including both readings of every gap. Matching lookup is an involution
with no fixed point on the finite support by `Perfect.closed`.
-/
namespace Qwe.Rauzy.Diagram

variable {F : Frame} {m m' : Place} {s t : State} {b : Bool} {x y z : Point}

def T (F : Frame) := partner (endpoints F.top)
def B (F : Frame) := partner (endpoints F.bottom)
def L (F : Frame) (m : Place) (s : State) := partner (auxiliary m F.root s.2)
def R₀ (F : Frame) (m : Place) (s : State) := partner (auxiliary m F.root s.1)

private theorem nonempty (h : Distinct s) (b : Bool) : side s b ≠ [] := by
  obtain ⟨x,y,u,v,top,bot,_⟩ := h
  change names s.1 = _ at top
  change names s.2 = _ at bot
  cases b
  · intro e
    change s.1 = [] at e
    rw [e] at top
    contradiction
  · intro e
    change s.2 = [] at e
    rw [e] at bot
    contradiction

private theorem reverse_gap {g : Signed.Row} {u : Row} (h : (x,y,g) ∈ gaps m z u) :
    (y,x,Signed.bar g) ∈ gaps m z u := by
  induction u with
  | nil => contradiction
  | cons a u ih =>
    rw [gaps] at h ⊢
    rcases List.mem_append.mp h with e | e
    · apply List.mem_append_left
      simp only [both,List.mem_cons,Prod.mk.injEq,List.not_mem_nil,or_false] at e
      rcases e with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ <;> simp [both]
    · exact List.mem_append_right _ (ih e)

theorem Displays.reverse (h : Displays F m s) {g : Signed.Row} (a : (x,y,g) ∈ F.row b) :
    (y,x,Signed.bar g) ∈ F.row b :=
  (h.row b).mem_iff.mp (reverse_gap ((h.row b).mem_iff.mpr a))

theorem Displays.front_ne (h : Displays F m s) (r : Regular F) (d : Distinct s) (b : Bool) :
    front m F.root (side s b) ≠ F.root := by
  have p := h.aux_perfect r b (nonempty d b)
  exact (p.paired (x := F.root) (y := front m F.root (side s b)) List.mem_cons_self).1.symm

/-- The new common start is the point reached by crossing the old gap.
    Its reference word can be read forwards or backwards. -/
theorem Formula.cross (f : Formula F m m' s b t) (h : Displays F m s) (r : Regular F) :
    let a := front m F.root (side s (!b))
    let u := initial m' F.root (side t (!b))
    let E := F.row (!b)
    partner (endpoints E) a = u ∧
      ∃ y ys, side s (!b) = y :: ys ∧ label E a = y.gap ∧ label E u = Signed.bar y.gap := by
  obtain ⟨y,ys,e,g⟩ := f.gap
  exact ⟨(h.gap_perfect r _).get (List.mem_map_of_mem (f := fun x : Arc => (x.1,x.2.1)) g),
    y,ys,e,get_label (r.row_nodup _) g,get_label (r.row_nodup _) (h.reverse g)⟩

theorem Formula.evaluate (f : Formula F m m' s b t) (h : Displays F m s)
    (r : Regular F) (d : Distinct s) :
    front m' F.root (side t (!b)) =
      partner (auxiliary m F.root (side s b))
        (partner (endpoints (F.row (!b))) (front m F.root (side s (!b)))) := by
  rw [(f.cross h r).1]
  exact ((h.aux_perfect r b (nonempty d b)).get f.next).symm

/-- With a top loss, the lower head wins. -/
theorem top_loses (h : Displays F m s) (r : Regular F) (v : Valid s)
    (d : Distinct s) (turn : Turn s true t) :
    ∃ n, Displays F n t ∧ L F n t = L F m s ∧
      front n F.root t.1 = L F m s (T F (front m F.root s.1)) ∧
      front n F.root t.1 ≠ F.root := by
  obtain ⟨n,h',a⟩ := turn_formula h v turn
  have dt : Distinct t := by cases turn; assumption
  exact ⟨n,h',congrArg partner a.fixed,a.evaluate h r d,h'.front_ne r dt false⟩

/-- With a bottom loss, the upper head wins. -/
theorem bottom_loses (h : Displays F m s) (r : Regular F) (v : Valid s)
    (d : Distinct s) (turn : Turn s false t) :
    ∃ n, Displays F n t ∧ R₀ F n t = R₀ F m s ∧
      front n F.root t.2 = R₀ F m s (B F (front m F.root s.2)) ∧
      front n F.root t.2 ≠ F.root := by
  obtain ⟨n,h',a⟩ := turn_formula h v turn
  have dt : Distinct t := by cases turn; assumption
  exact ⟨n,h',congrArg partner a.fixed,a.evaluate h r d,h'.front_ne r dt true⟩

/-- A single rooted diagram on 2n points suffices along the whole path.
    The transport witness contains the directed gap and head update at
    every step, including identity moves. -/
theorem fixed_frame {as : List Act} (p : Path s as t) (v : Valid s) (d : Distinct s) :
    ∃ F m n, Regular F ∧ F.points.length = 2 * s.1.length ∧
      Displays F m s ∧ Displays F n t ∧ Transport F s m as t n := by
  obtain ⟨F,m,r,h,len⟩ := display_exists v d
  obtain ⟨n,h',transport⟩ := path_formula h v p
  exact ⟨F,m,n,r,by simpa [Frame.points],h,h',transport⟩

end Qwe.Rauzy.Diagram
