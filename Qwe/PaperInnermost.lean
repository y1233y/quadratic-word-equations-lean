import Qwe.PaperChordSigns
import Qwe.PaperChordIntervals
import Qwe.PaperFourLift

/-! §8.4. Handle a crossing on two restored chords by the conditional
exchange. Otherwise descend to a same-side chord with no intervening
traversal, and read off adjacency in both rows. -/
namespace Qwe.Rauzy.PaperChord.Innermost
open Select Promote Near Marked
variable {s : State} {i j e a b k z : Nat}
private def seen (r : Row) (i j e : Nat) : Bool :=
  signAt r e ^^ decide ((names r).idxOf i < (names r).idxOf e ∧
    (names r).idxOf e < (names r).idxOf j)

theorem directions (v : Proper s) (hi : 6 ≤ mu s) (no : ¬seven s) (cl : Clear s)
    (p : Shape s i j) (m : Other s e) (a : e ≠ i) (b : e ≠ j) :
    Select.Neg s e ↔ ¬ ((U s i < U s e ∧ U s e < U s j) ↔
      (V s i < V s e ∧ V s e < V s j)) := by
  have eq : seen s.1 i j e = seen s.2 i j e := by
    obtain ⟨P,rfl,rfl,rfl⟩ := decompose v cl p
    have miss : e ∉ P.base := by
      have na : e ≠ P.A.name := m.2.1
      have nd : e ≠ P.D.name := m.2.2
      simp [Board.base,na,nd,a,b]
    have mem := (List.mem_append.mp (P.top_perm.mem_iff.mp m.1)).resolve_left miss
    obtain ⟨k,rfl⟩ := List.mem_iff_get.mp mem
    obtain ⟨D,chart⟩ := P.index v.1
    apply P.along v.1 chart k
    apply Bool.eq_false_iff.mpr
    exact fun bad => no (P.seven v hi cl p chart k bad)
  change (signAt s.1 e != signAt s.2 e) = true ↔ _
  unfold seen at eq
  unfold U V
  grind

structure Context (s : State) : Prop where
  v : Proper s
  hi : 6 ≤ mu s
  no : ¬seven s
  noTrip : ¬ToSeven s
  clear : Clear s
  base : Base s

theorem Context.bounds (c : Context s) (m : Other s z) :
    U s (X s) < U s z ∧ U s z < U s (Y s) ∧ V s (Y s) < V s z ∧ V s z < V s (X s) := by
  have := u_zero c.v
  have := v_zero c.v
  have := u_ne m.1 (x_mem c.v) m.2.1
  have := v_ne c.v m.1 (y_mem c.v) m.2.2
  have := u_ne m.1 (y_mem c.v) m.2.2
  have := v_ne c.v m.1 (x_mem c.v) m.2.1
  have := c.clear.1 z m.1
  have := c.clear.2 z m.1
  omega

def Minus (s : State) (x : Nat) := Other s x ∧ Select.Neg s x
def Between (s : State) (a k z : Nat) :=
  (U s a < U s z ∧ U s z < U s k) ∨ (U s k < U s z ∧ U s z < U s a) ∨
  (V s a < V s z ∧ V s z < V s k) ∨ (V s k < V s z ∧ V s z < V s a)

def distance (s : State) (a k : Nat) := (U s a - U s k) + (U s k - U s a)

private theorem rule (c : Context s) (a₁ : Minus s a) (b₁ : Minus s b) (m : Other s z)
    (za : z ≠ a) (zb : z ≠ b) (lo : U s a < U s b) (lo' : V s a < V s b) :
    Select.Neg s z ↔ ¬ ((U s a < U s z ∧ U s z < U s b) ↔
      (V s a < V s z ∧ V s z < V s b)) := by
  obtain ⟨_,_,p⟩ := c.base
  have full {x} (h : Minus s x) : Both s x :=
    ⟨h.1,(c.bounds h.1).2.1,(c.bounds h.1).2.2.2⟩
  exact directions c.v c.hi c.no c.clear
    ⟨p.first,p.second,full a₁,full b₁,a₁.2,b₁.2,lo,lo'⟩ m za zb

set_option maxHeartbeats 1600000 in
/-- §8.4, the crossing case. Restore exactly the two specified
chords in the given chart. Their principal matrix is [0,1;1,0].
The six-name diagram either has path differences three for both
chords, or the exchange lifts to a round trip through seven names. -/
theorem crossing (P : Board) (v : Proper P.state) (hi : 6 ≤ mu P.state)
    (cl : Clear P.state) (p : Shape P.state P.B.name P.C.name)
    {D : Chords.Diagram P.extra.length} (chart : Chart D P.extra.get P.word)
    (u w : Fin P.extra.length) (ne : u ≠ w) (diag : ∀ x, D.same x = false)
    (cross : D.H u w = true) :
    (Three P.state P.B.name P.C.name (P.extra.get u) ∧
     Three P.state P.B.name P.C.name (P.extra.get w)) ∨ ToSeven P.state := by
  let f := Chords.Diagram.pair u w
  have inj : ∀ a b, f a = f b → a = b := by
    intro a b eq
    simp only [f,Chords.Diagram.pair] at eq
    split at eq <;> split at eq <;> omega
  obtain ⟨t,pr,vt,perm,n,c,base,e,one,_⟩ := P.principal v cl p chart f inj
  have zero (x : Fin P.extra.length) : D.H x x = false := by simp [Chords.Diagram.H,diag]
  have reg : (D.restrict f inj).Regular := by
    intro x h a
    have l := h 0
    have r := h 1
    have el : List.finRange 2 = [0,1] := by decide
    have a0 : f 0 = u := rfl
    have a1 : f 1 = w := rfl
    simp only [Chords.Diagram.dot,el,Chords.parity,D.principal _ inj,a0,a1,D.symmetric w u,
      cross,zero,Bool.true_and,Bool.false_and,Bool.false_xor,Bool.xor_false] at l r
    rcases (show a=0 ∨ a=1 by omega) with rfl|rfl <;> assumption
  rcases conditional v hi cl pr vt n c base (one.mp reg) with all|trip
  · have mi : Mem t P.B.name := perm.mem_iff.mpr (by simp [Board.base])
    have mj : Mem t P.C.name := perm.mem_iff.mpr (by simp [Board.base])
    have shape := e.pull vt p mi mj
    have three (a : Fin 2) : Three P.state P.B.name P.C.name (P.extra.get (f a)) := by
      let x := P.extra.get (f a)
      have no : x ∉ P.base := fun h => (P.partition v.1).2.2.1 x h (P.extra.get_mem _)
      simp only [Board.base,List.mem_cons,List.not_mem_nil,or_false,not_or] at no
      have hx : P.A.name = X t := e.x
      have hy : P.D.name = Y t := e.y
      have m : Other t x :=
        ⟨perm.mem_iff.mpr (List.mem_append_right _ (P.chosen_mem.mpr ⟨a,rfl⟩)),
          fun h => no.1 (h.trans hx.symm),fun h => no.2.2.2 (h.trans hy.symm)⟩
      exact (three_iff e mi mj m.1).mpr (all _ _ shape _ m no.2.1 no.2.2.1)
    exact .inl ⟨three 0,three 1⟩
  · exact .inr trip

set_option maxHeartbeats 1600000 in
/-- The two-by-two matrix on k and z has zero diagonal.
If they cross, it is invertible, and the six-name exchange applies.
If they do not cross, a visit between the ends of the same-side
chord forces the second visit there as well. -/
theorem restore (c : Context s) (p : Shape s i j) (mk : Minus s k) (mz : Other s z)
    (ki : k ≠ i) (kj : k ≠ j) (zi : z ≠ i) (zj : z ≠ j) (zk : z ≠ k) :
    (Side s i j k → Matched s i k z) ∧ (Side s j i k → Matched s j k z) := by
  obtain ⟨P,rfl,rfl,rfl⟩ := decompose c.v c.clear p
  have extra {x} (mx : Other P.state x) (hi : x ≠ P.B.name) (hj : x ≠ P.C.name) :
      x ∈ P.extra := by
    have a : x ≠ P.A.name := mx.2.1
    have b : x ≠ P.D.name := mx.2.2
    exact (List.mem_append.mp (P.top_perm.mem_iff.mp mx.1)).resolve_left
      (by simp [Board.base,a,b,hi,hj])
  obtain ⟨u,rfl⟩ := List.mem_iff_get.mp (extra mk.1 ki kj)
  obtain ⟨w,rfl⟩ := List.mem_iff_get.mp (extra mz zi zj)
  have ne : u ≠ w := by rintro rfl; exact zk rfl
  obtain ⟨D,chart⟩ := P.index c.v.1
  by_cases cross : D.H u w = true
  · have zero (x : Fin P.extra.length) : D.same x = false :=
      Bool.eq_false_iff.mpr (fun bad => c.no (P.seven c.v c.hi c.clear p chart x bad))
    have both := (crossing P c.v c.hi c.clear p chart u w ne zero cross).resolve_right c.noTrip
    exact False.elim (both.1.1 mk.2)
  have up := p.up
  have down := p.down
  constructor <;> intro side <;> apply no_cross_interval P c.v.1 chart u w ne cross <;>
    unfold Side at side <;> unfold consecutive <;> omega

set_option maxHeartbeats 1000000 in
theorem uncrossed (c : Context s) (ma : Minus s a) (mb : Minus s b) (mk : Minus s k)
    (side : Side s a b k) (mz : Other s z) (inside : Between s a k z) :
    Minus s z ∧ Side s a b z ∧ distance s a z < distance s a k ∧
    ((U s a < U s z ∧ U s z < U s k ∧ V s k < V s z ∧ V s z < V s a) ∨
     (U s k < U s z ∧ U s z < U s a ∧ V s a < V s z ∧ V s z < V s k)) := by
  unfold Side at side
  unfold Between at inside
  have za : z ≠ a := by rintro rfl; omega
  have zb : z ≠ b := by rintro rfl; omega
  have zk : z ≠ k := by rintro rfl; omega
  obtain ⟨_,_,p⟩ := c.base
  have full {x} (h : Minus s x) : Both s x :=
    ⟨h.1,(c.bounds h.1).2.1,(c.bounds h.1).2.2.2⟩
  have ka : k ≠ a := by rintro rfl; omega
  have kb : k ≠ b := by rintro rfl; omega
  have both : Matched s a k z := by
    rcases side.2 with u|u
    · have sh : Shape s a b :=
        ⟨p.first,p.second,full ma,full mb,ma.2,mb.2,u.1,u.2.2.1⟩
      exact (restore c sh mk mz ka kb za zb zk).1 side
    · have sh : Shape s b a :=
        ⟨p.first,p.second,full mb,full ma,mb.2,ma.2,u.1,u.2.2.1⟩
      exact (restore c sh mk mz kb ka zb za zk).2 side
  have h := rule c ma mb mz za zb
  have l := rule c mb ma mz zb za
  unfold Matched at both
  refine ⟨⟨mz,?_⟩,?_,?_,?_⟩ <;> grind [Side,distance]

def Adjacent (s : State) (a k : Nat) :=
  (U s k = U s a + 1 ∧ V s a = V s k + 1) ∨
  (U s a = U s k + 1 ∧ V s k = V s a + 1)

private theorem adjacent (c : Context s) (ma : Other s a) (mk : Other s k)
    (top : U s a < U s k) (bot : V s k < V s a)
    (none : ∀ z, Other s z → ¬Between s a k z) :
    U s k = U s a + 1 ∧ V s a = V s k + 1 := by
  have ha := c.bounds ma
  have hk := c.bounds mk
  constructor
  · by_cases step : U s k = U s a + 1
    · exact step
    have le : U s a + 1 < (names s.1).length :=
      Nat.lt_trans (by omega : U s a + 1 < U s k) (List.idxOf_lt_length_of_mem mk.1)
    let z := (names s.1)[U s a + 1]
    have e : U s z = U s a + 1 := c.v.1.1.idxOf_getElem _ le
    have oz : Other s z := ⟨List.getElem_mem _,fun h => by rw [h] at e; omega,
      fun h => by rw [h] at e; omega⟩
    exact False.elim (none z oz (.inl ⟨by omega,by omega⟩))
  · by_cases step : V s a = V s k + 1
    · exact step
    have le : V s k + 1 < (names s.2).length :=
      Nat.lt_trans (by omega : V s k + 1 < V s a)
        (List.idxOf_lt_length_of_mem (c.v.1.2.mem_iff.mp ma.1))
    let z := (names s.2)[V s k + 1]
    have e : V s z = V s k + 1 := (c.v.1.2.nodup c.v.1.1).idxOf_getElem _ le
    have oz : Other s z := ⟨c.v.1.2.mem_iff.mpr (List.getElem_mem _),fun h => by rw [h] at e; omega,
      fun h => by rw [h] at e; omega⟩
    exact False.elim (none z oz (.inr (.inr (.inr ⟨by omega,by omega⟩))))

theorem descend {k : Nat} (c : Context s) (ma : Minus s a) (mb : Minus s b) (mk : Minus s k)
    (side : Side s a b k) :
    ∃ z, Minus s z ∧ Side s a b z ∧ Adjacent s a z := by
  by_cases inner : ∃ z, Other s z ∧ Between s a k z
  · obtain ⟨z,m,l⟩ := inner
    obtain ⟨m',t,lt,_⟩ := uncrossed c ma mb mk side m l
    exact descend c ma mb m' t
  have no : ∀ z, Other s z → ¬Between s a k z := fun z m h => inner ⟨z,m,h⟩
  refine ⟨k,mk,side,?_⟩
  rcases side.1 with ⟨t,u⟩|⟨t,u⟩
  · exact .inl (adjacent c ma.1 mk.1 t u no)
  · exact .inr (adjacent c mk.1 ma.1 t u (fun z m h => no z m (by unfold Between at h ⊢; omega)))
termination_by distance s a k
decreasing_by exact lt

theorem choose (c : Context s) (p : Shape s i j) (me : Minus s e) (a : e ≠ i) (b : e ≠ j) :
    ∃ z, Minus s z ∧ z ≠ i ∧ z ≠ j ∧ (Adjacent s i z ∨ Adjacent s j z) := by
  have u := p.up
  have v := p.down
  have ui := u_ne me.1.1 p.one.1.1 a
  have vi := v_ne c.v me.1.1 p.one.1.1 a
  have uj := u_ne me.1.1 p.two.1.1 b
  have vj := v_ne c.v me.1.1 p.two.1.1 b
  have eq := (directions c.v c.hi c.no c.clear p me.1 a b).mp me.2
  have mi : Minus s i := ⟨p.one.1,p.minus⟩
  have mj : Minus s j := ⟨p.two.1,p.minus'⟩
  have side : Side s i j e ∨ Side s j i e := by unfold Side; omega
  rcases side with h|h
  · obtain ⟨z,m,l,d⟩ := descend c mi mj me h
    unfold Side at l
    exact ⟨z,m,by rintro rfl; omega,by rintro rfl; omega,.inl d⟩
  · obtain ⟨z,m,l,d⟩ := descend c mj mi me h
    unfold Side at l
    exact ⟨z,m,by rintro rfl; omega,by rintro rfl; omega,.inr d⟩

end Qwe.Rauzy.PaperChord.Innermost
