import Qwe.MatchingLinked
import Qwe.MatchingCycle
import Qwe.Residual
import Qwe.RoundTrip
import Qwe.LiftProject
import Qwe.LiftIrred

/-! The concrete geometric hypotheses for the paper. A common rooted
frame is selected once per component, before counting cycles. -/
namespace Qwe.Rauzy.Marked
open Diagram
noncomputable section

variable {s t u : State} {F : Frame} {a b : Nat}

inductive Connected (F : Frame) : Point → Point → Prop where
  | self (x : Point) : Connected F x x
  | edge {x y : Point} {g : Signed.Row} (h : (x,y,g) ∈ F.top ++ F.bottom) :
      Connected F x y
  | symm {x y : Point} : Connected F x y → Connected F y x
  | trans {x y z : Point} : Connected F x y → Connected F y z → Connected F x z

/-- Each connected component of the two perfect matchings is one
alternating cycle, including a parallel top-bottom pair. -/
def classes (F : Frame) : List (Point → Prop) := by
  classical
  exact (F.points.map (Connected F)).eraseDups

theorem classes_mem (x : Point) (hx : x ∈ F.points) :
    Connected F x ∈ classes F := by
  classical
  exact List.mem_eraseDups.mpr (List.mem_map.mpr ⟨_,hx,rfl⟩)

theorem same_class (x y : Point) :
    Connected F x = Connected F y ↔ Connected F x y := by
  constructor
  · intro eq
    rw [eq]
    exact .self _
  · intro r
    exact funext fun z => propext ⟨fun h => .trans (.symm r) h,fun h => .trans r h⟩

def available (s : State) (F : Frame) := Regular F ∧ ∃ m, Displays F m s

private def chooseFrame (A : Frame → Prop) : Frame := by
  classical
  exact if e : ∃ F, A F then Classical.choose e else ⟨none,[],[]⟩

def frame (s : State) := chooseFrame (available s)

theorem frame_ok (v : Valid s) (d : Distinct s) :
    Regular (frame s) ∧ (frame s).points.length = 2 * s.1.length ∧
    ∃ m, Displays (frame s) m s := by
  obtain ⟨F,m,reg,h,_⟩ := display_exists v d
  have existsFrame : ∃ F, available s F := ⟨F,reg,m,h⟩
  have ok : available s (frame s) := by
    rw [frame,chooseFrame,dite_eq_left existsFrame]
    exact Classical.choose_spec existsFrame
  obtain ⟨reg',m',d'⟩ := ok
  exact ⟨reg',by simpa [Frame.points] using
    (d'.top.length_eq.symm.trans (gaps_length ..)),m',d'⟩

theorem frame_eq (p : Linked s t) : frame s = frame t := by
  have eq : available s = available t := funext fun F =>
    propext (and_congr_right fun _ => p.displays)
  exact congrArg chooseFrame eq

def cycles (s : State) := (classes (frame s)).length
def mu (s : State) := (frame s).points.length / 2 - cycles s

theorem mu_eq (v : Valid s) (d : Distinct s) :
    mu s = s.1.length - cycles s := by
  rw [mu,(frame_ok v d).2.1]
  omega

theorem invariant (p : Linked s t) : mu s = mu t := by
  rw [mu,mu,cycles,cycles,frame_eq p]

def P : State :=
  ([⟨0,false,[]⟩,⟨1,false,[]⟩,⟨2,false,[]⟩,⟨3,false,[]⟩],
   [⟨3,false,[]⟩,⟨1,true,[]⟩,⟨2,true,[]⟩,⟨0,false,[]⟩])

def Projects (s v : State) :=
  ∃ keep d, Plus.Ready keep s.1 ∧ Plus.Ready keep s.2 ∧ Projection.Model keep s v d

def projectsP (s : State) := ∃ v, Projects s v ∧ Bare P v

def Q (s : State) :=
  Proper s ∧ s.1.length = 7 ∧ cycles s = 1 ∧ projectsP s

/-- The intervening projection need not itself be irreducible. -/
def visit (k : Nat) (target : State → Prop) (s : State) :=
  ∃ v w r as bs, Projects s v ∧ v.1.length = k ∧ Path v as w ∧
    target w ∧ Path w bs r ∧ Bare v r

def four := visit 4 (Bare P)
def seven := visit 7 Q

def geometry (a b : Nat) (le : a ≤ b) : Geometry :=
  ⟨mu,four,seven,a,b,le⟩

/-- Passing through the target on the small pair lifts to a literal
round trip. A visit to an equivalent endpoint permits repetition of
the winning word, with all gap directions restored at the end. -/
theorem lift_visit {k : Nat} {target : State → Prop} (h : visit k target s)
    (v : Valid s) (i : Irred s) :
    ∃ w d as bs, target w ∧ Path s as (expandState d w) ∧
      Path (expandState d w) bs s ∧ Irred (expandState d w) ∧
      runs as ≤ SmallSize.bound k ∧ runs bs ≤ SmallSize.bound k := by
  obtain ⟨z,w,r,as,bs,⟨keep,d,_,_,model⟩,len,p,q,t,hb⟩ := h
  obtain ⟨_,_,_,cs,ret,_,_⟩ := (p.append t).round_trip model.valid hb
  obtain ⟨ps,toW,b1⟩ := SmallSize.shorten model.valid p
  obtain ⟨qs,toZ,b2⟩ := SmallSize.shorten (p.valid model.valid) (t.append ret)
  rw [len] at b1
  rw [←p.length,len] at b2
  obtain ⟨us,out,eu,_,_⟩ := model.lift v toW
  obtain ⟨vs,back,ev,_,_⟩ := toZ.lift d (out.valid v)
  rw [model.exactRows] at back
  refine ⟨w,d,us,vs,q,out,back,back.irred (out.valid v) i,?_,?_⟩
  · rw [eu]; exact Nat.le_trans (runs_le_length _) b1
  · rw [ev]; exact Nat.le_trans (runs_le_length _) b2

/-- For the two large-rank entry and representative arguments we may
compute μ at any state linked to the initial one. -/
theorem high {k : Nat} (link : Linked s t) (h : k ≤ mu s) : k ≤ mu t :=
  (invariant link) ▸ h

theorem high_iff {k : Nat} (v : Valid s) (d : Distinct s) (pos : 0 < k) :
    k ≤ mu s ↔ k + cycles s ≤ s.1.length := by
  rw [mu_eq v d]
  omega

/-- The concrete version of the five residual obligations. Only the
radii are parameters. These are premises, not an existence claim. -/
theorem certificate {D : Nat} (le : a ≤ b) (dm : DayManea D)
    (claims : (geometry a b le).Obligations) :
    ∃ K, CertificateBound K 15 :=
  (reduction dm claims).2.2

end
end Qwe.Rauzy.Marked
