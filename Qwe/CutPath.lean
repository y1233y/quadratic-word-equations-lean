import Qwe.MarkerBound
import Qwe.ShuffleDecode
import Qwe.RootStable
import Qwe.CutFrame

/-! Group the original moves between successive contractible states.
Each group is decoded in the canonical expansion, irrespective of
the renaming chosen at the previous group. -/
namespace Qwe.Rauzy.Marked.Cuts

open Diagram Chains.Distribution Markers

def expand (M : Kit) : Expand :=
  fun s A => (deck A M.top M.bottom).expand s

theorem lift (M : Kit) : Lift (expand M) :=
  ⟨Shuffle.transport M.top M.bottom,Shuffle.shift M.top M.bottom⟩

structure Code (F : Frame) (M : Kit) (s v : State) (A : Lists) : Prop where
  small : Proper v
  clean : Clean (names v.1) A
  yes : ∀ i ∈ ids (names v.1) A, ∀ b e, marker F b (directed (M.word b) (i,e))
  no : ∀ b, ∀ x ∈ head v b, ¬ marker F b x.gap
  eq : Equivalent s (expand M v A)

variable {s t v : State} {F : Frame} {m : Place} {M : Kit} {A : Lists}
  {as : List Act} {a : Act}

/-- Lemma 35 bounds a retained interval by the two head lists and its
final move. The order of the list removals is the original one. -/
theorem Code.interval_bound (c : Code F M s v A) (valid : Valid s)
    (p : Shuffle.Interval (marker F) (expand M v A) as a t) :
    (as ++ [a]).length ≤ s.1.length := by
  obtain ⟨b,rfl⟩ := Shuffle.Board.of_distinct c.small.1 c.small.2.1
  let D := deck A M.top M.bottom
  have good : Shuffle.Good (marker F) (b.layout D)
      (Shuffle.seq M.top M.bottom A b.x) (Shuffle.seq M.top M.bottom A b.y) :=
    ⟨Shuffle.marked_seq M.top M.bottom c.yes List.mem_cons_self,
      Shuffle.marked_seq M.top M.bottom c.yes (c.small.1.2.mem_iff.mpr List.mem_cons_self),
      c.no false b.x List.mem_cons_self,c.no true b.y List.mem_cons_self⟩
  have val := c.eq.valid valid
  rw [c.eq.length]
  unfold expand at p val ⊢
  rw [b.expand_input] at p val ⊢
  exact Nat.le_of_lt (p.bound good val)

theorem one (d : Displays F m s) (r : Regular F)
    (valid : Valid s) (p : Shuffle.Interval (marker F) s as a t)
    (it : Irred t) (c : Code F M s v A) :
    ∃ w B, Observed (expand M) s.1.length v A w B ∧ Code F M t w B := by
  obtain ⟨_,_,z,interval,e,_,_⟩ := p.equiv c.eq
  obtain ⟨w,B,move,batch,proper,ok,eq⟩ :=
    Shuffle.decode M.top M.bottom c.small c.clean c.yes c.no interval (e.irred it)
  have endEq : Equivalent t (expand M w B) := e.trans eq
  obtain ⟨yes,no⟩ := stable M d r c.small move batch c.yes c.no
  have cost := interval.cost_equiv (Equivalent.refl _) eq (c.interval_bound valid interval)
  exact ⟨w,B,.cons move batch cost .nil,
    proper,ok,yes,no,endEq⟩

theorem decode (r : Regular F) (idx : Indexed F) (valid : Valid s) (ds : Distinct s)
    (p : Path s as t) (it : Irred t) (src : CanContract F s) (dst : CanContract F t)
    (c : Code F M s v A) :
    ∃ w B, Observed (expand M) s.1.length v A w B ∧ Code F M t w B := by
  let P := fun (u : State) (_ : List Act) =>
    ∀ {x : State} {X : Lists}, Code F M u x X →
      ∃ y Y, Observed (expand M) u.1.length x X y Y ∧ Code F M t y Y
  have h : P s as := by
    refine interval_induction (P := P) idx valid ds p src dst ?_ ?_
    · exact fun {x X} code => ⟨x,X,.nil,code⟩
    · intro u w bs cs a vu _ cu _ interval tail ih x X code
      obtain ⟨_,d,_⟩ := cu
      obtain ⟨y,Y,pre,mid⟩ := one d r vu interval
        (tail.irred (interval.path.valid vu) it) code
      obtain ⟨z,Z,post,last⟩ := ih mid
      rw [←interval.path.length] at post
      exact ⟨z,Z,pre.append post,last⟩
  exact h c

theorem shorten (r : Regular F) (idx : Indexed F) (valid : Valid s) (ds : Distinct s)
    (p : Path s as t) (it : Irred t) (src : CanContract F s) (dst : CanContract F t)
    (c : Code F M s v A) (size : v.1.length ≤ 10)
    (amount : mass (names v.1) A ≤ s.1.length) (pos : 0 < s.1.length) :
    Cost (coefficient * s.1.length^2) s t := by
  obtain ⟨_,_,path,last⟩ := decode r idx valid ds p it src dst c
  exact (path.shorten (lift M) c.small last.small.2.2 c.clean size amount pos).equiv
    c.eq.symm last.eq.symm

end Qwe.Rauzy.Marked.Cuts
