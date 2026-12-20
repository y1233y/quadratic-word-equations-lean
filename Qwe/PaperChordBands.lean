import Qwe.PaperChordSigns
import Qwe.NearTriple

/-! The order of pairs in §14.2. The orientation test can be applied
with any two ordered negative names as the distinguished names. -/
namespace Qwe.Rauzy.PaperChord
open Select Promote Near Marked
variable {s : State} {i j x y : Nat}

/-- In these six orders two positive chords cross, at least one
of the chords using paths 2 and 7 or paths 4 and 5. -/
def Exception (s : State) (i j x y : Nat) :=
  ¬ Select.Neg s x ∧ ¬ Select.Neg s y ∧
  U s x < U s y ∧ V s y < V s x ∧
  ((U s j < U s x ∧ V s j < V s y) ∨
   (U s j < U s x ∧ V s y < V s i ∧ V s j < V s x) ∨
   (U s x < U s i ∧ U s j < U s y ∧ V s j < V s y) ∨
   (U s x < U s i ∧ U s j < U s y ∧ V s x < V s i) ∨
   (U s y < U s i ∧ V s y < V s i ∧ V s j < V s x) ∨
   (U s y < U s i ∧ V s x < V s i))

def Rule (s : State) (i j x : Nat) :=
  Select.Neg s i → Select.Neg s j → U s i < U s j → V s i < V s j → x ≠ i → x ≠ j →
  (Select.Neg s x ↔ ¬ ((U s i < U s x ∧ U s x < U s j) ↔
    (V s i < V s x ∧ V s x < V s j)))

theorem rule (c : Context s i j) {a b z : Nat}
    (ma : Other s a) (mb : Other s b) (mz : Other s z) : Rule s a b z := by
  intro na nb u w e f
  have both {x} (m : Other s x) : Both s x := ⟨m,(c.inner m).2.1,(c.inner m).2.2.2⟩
  exact directions c.ok c.hi c.far c.cl
    ⟨c.sh.first,c.sh.second,both ma,both mb,na,nb,u,w⟩ mz e f

set_option maxHeartbeats 1500000 in
theorem pair (c : Context s i j) (mx : Other s x) (my : Other s y)
    (a : ¬Exception s i j x y) (b : ¬Exception s i j y x) :
    RegularPair s (band s i j x) (band s i j y) x y := by
  have mi := c.sh.one.1
  have mj := c.sh.two.1
  have ni := c.sh.minus
  have nj := c.sh.minus'
  have up := c.sh.up
  have down := c.sh.down
  have unique {a b} (u : Other s a) (w : Other s b) :
      (a = b ↔ U s a = U s b) ∧ (a = b ↔ V s a = V s b) :=
    ⟨⟨congrArg _,fun h => Classical.byContradiction fun n => u_ne u.1 w.1 n h⟩,
     ⟨congrArg _,fun h => Classical.byContradiction fun n => v_ne c.ok u.1 w.1 n h⟩⟩
  have ux := unique mx mi
  have vx := unique mx mj
  have uy := unique my mi
  have vy := unique my mj
  have xy := unique mx my
  have dx := rule c mi mj mx
  have dy := rule c mi mj my
  have ix := rule c mi mx my
  have iy := rule c mi my mx
  have xi := rule c mx mi my
  have yi := rule c my mi mx
  have jx := rule c mj mx my
  have jy := rule c mj my mx
  have xj := rule c mx mj my
  have yj := rule c my mj mx
  have zi := rule c mx my mi
  have zj := rule c mx my mj
  have wi := rule c my mx mi
  have wj := rule c my mx mj
  unfold Rule at dx dy ix iy xi yi jx jy xj yj zi zj wi wj
  unfold Exception at a b
  unfold RegularPair lower band
  unfold Select.Neg at *
  grind (branches := 3000)
end Qwe.Rauzy.PaperChord
