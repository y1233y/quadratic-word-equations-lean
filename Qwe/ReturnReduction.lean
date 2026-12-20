import Qwe.ReturnSeparate

/-! Reduction of all histories to two static order questions. The
separated pair occurs after our short standardization. The insertion
case is tested immediately before the final R step. -/
namespace Qwe.Rauzy.Return
open Select Marked
variable {s t root : State} {d r : Bool} {a b j : Nat} {e : Act} {le : a ≤ b}

def Before (s : State) (d : Bool) (i : Nat) :=
  ∃ z, Active s z ∧ pos s d z < pos s d i

/-- In row r the negative j lies between active names, in the
opposite row it is outside. The last condition excludes the exception
in the induced path lemma, where q is first on the opposite side. -/
structure Insertion (s : State) (e : Act) (t : State) (d r : Bool) (j : Nat) : Prop where
  move : Critical s e t d
  letter : Mark t j
  early : Before t r j
  late : Inner t r j
  out : ¬ Inner t (!r) j
  choice : pos t r e.2.loser < pos t r j ∨ Before t (!r) e.2.loser

theorem opposite (l : Layout s e.2 t d) (m : Move s e t) (p : Proper s)
    (v : Proper t) (neg : e.2.negWin = true) (hit : HasPositiveHead t) :
    Active t (head t (!d)) := by
  obtain ⟨z,hz,zero⟩ := opp_head l m p.1 neg hit
  rwa [←head_eq v (hz.positive v.1).1 zero]

namespace Critical
variable (c : Critical s e t d)
include c

theorem negative : e.2.negWin = true := ((Bool.and_eq_true _ _).mp c.lost).1

theorem winner : Mark t e.2.winner :=
  ⟨(mem_step c.step).mp (c.rows.winner c.start.1),
    (flags c.step c.start.1).2.1.trans c.negative⟩

theorem opp : Active t (head t (!d)) :=
  opposite c.rows c.step c.start c.finish c.negative c.active.1

theorem near : pos t (!d) e.2.loser = pos t (!d) e.2.winner + 1 :=
  c.rows.precede c.finish.1 c.negative

theorem other : Before t (!d) e.2.loser := by
  refine ⟨_,c.opp,?_⟩
  rw [head_zero,c.near]
  omega

theorem inside (r : Bool) : Inner t r e.2.winner := by
  refine ⟨_,c.active,?_⟩
  rcases nondist d r with rfl|rfl
  · exact head_first c.rows c.step c.start.1 c.negative _ c.active
  · rw [c.near]
    omega

theorem late_info (h : Late t d j) :
    Mark t j ∧ e.2.winner ≠ j ∧ ∀ r, ¬Interval t r e.2.winner j := by
  obtain ⟨mj,nj,i,mi,pi,lt⟩ := h
  have zero := c.rows.win_head
  have ne : e.2.winner ≠ j := fun eq => by rw [eq] at zero; omega
  have mk : Mark t j := ⟨mj,nj⟩
  refine ⟨mk,ne,fun r z => ?_⟩
  rcases nondist d r with rfl|rfl
  · have mid := (z.2 _ c.active).mp (head_first c.rows c.step c.start.1 c.negative _ c.active)
    have ai := before_active c.finish.1 mi pi c.active (Nat.lt_trans lt mid)
    have := (z.2 _ ai).mp (by
      have := c.winner.diff c.finish ai r
      omega)
    omega
  · have near := c.near
    have endpt := (z.2 _ c.active).mp (by omega)
    have := z.1
    omega

theorem opening : ∃ u, Standardized t u d := by
  have ne : e.2.loser ≠ head t (!d) := by
    intro h
    have near := c.near
    rw [h,head_zero] at near
    omega
  exact normalize c.finish c.opp ⟨_,c.active,ne⟩

/-- The apparent exception with q first, when the rows are interchanged,
would give the forbidden CdaB directly at the entry state. -/
theorem exception (clean : Clean t) (m : Mark t j)
    (_right : Inner t (!d) j) (out : ¬Inner t d j) :
    pos t (!d) e.2.loser < pos t (!d) j ∨ Before t d e.2.loser := by
  apply Classical.byContradiction
  intro bad
  have v := c.finish
  let x := e.2.winner
  let y := e.2.loser
  let z := head t (!d)
  have hx : x = head t d := head_eq v c.winner.mem c.rows.win_head
  have x0 : pos t d x = 0 := c.rows.win_head
  have z0 : pos t (!d) z = 0 := head_zero _ _
  have mz : Mem t z := head_mem v _
  have nz := (c.opp.positive v.1).2
  have my : Mem t y := (c.active.positive v.1).1
  have ny := (c.active.positive v.1).2
  have mx : Mem t x := c.winner.mem
  have nx : Negative.negative (forget t) x = true := c.winner.neg
  have nj : Negative.negative (forget t) j = true := m.neg
  have xy : x ≠ y := c.rows.diff
  have xz : x ≠ z := c.winner.ne v c.opp
  have yj : y ≠ j := (m.ne v c.active).symm
  have zj : z ≠ j := (m.ne v c.opp).symm
  have yz' : pos t (!d) y = pos t (!d) x + 1 := c.near
  have yz : y ≠ z := fun eq => by rw [eq] at yz'; omega
  have xj : x ≠ j := fun eq => out (eq ▸ c.inside d)
  have a0 := different v.1 d mx my xy
  have a1 := different v.1 d my mz yz
  have a2 := different v.1 d mz m.mem zj
  have b0 := different v.1 (!d) mz m.mem zj
  have b1 := different v.1 (!d) m.mem mx xj.symm
  have b2 := different v.1 (!d) my m.mem yj
  have b3 : ¬pos t (!d) y < pos t (!d) j := fun e => bad (.inl e)
  have a3 : ¬pos t d z < pos t d y := fun e => bad (.inr ⟨_,c.opp,e⟩)
  have a4 : ¬pos t d j < pos t d z := fun e => out ⟨_,c.opp,e⟩
  have fail := ordered_fail clean d [x,y,z,j] [z,j,x,y]
    (by simp [mx,my,mz,m.mem]) (by simp; grind) (congrArg some hx) rfl
    (by simp [List.pairwise_cons]; omega) (by simp [List.pairwise_cons]; omega)
  change Negative.negative (forget t) z = false at nz
  change Negative.negative (forget t) y = false at ny
  simp [Near.code,List.idxOf_cons,nx,ny,nz,nj,xy,xz,xj,yz,yj,zj] at fail
  exact fail (by decide +kernel)

theorem split (h : Late t d j) (clean : Clean t) {u : State}
    (path : Standardized t u d) (ok : Clean u) :
    Separated u ∨ ∃ r, Insertion s e t d r j := by
  obtain ⟨m,ne,guard⟩ := c.late_info h
  have p := c.finish
  have wi := path.mark p c.winner
  have wj := path.mark p m
  have all : ∀ r, Inner u r e.2.winner := fun r => (path.inner p r).mp (c.inside r)
  have outside := no_outside path.result ok wi all wj.mem
  by_cases left : Inner t d j
  · by_cases right : Inner t (!d) j
    · have both : ∀ r, Inner u r j := by
        intro r
        apply (path.inner p r).mp
        rcases nondist d r with rfl|rfl
        · exact left
        · exact right
      exact .inl (separate_pair path.result ok wi wj all both ne
        (fun r => path.guard p c.winner m c.rows.win_head (guard r)))
    · obtain ⟨_,_,i,mi,pi,lt⟩ := h
      obtain ⟨z,hz,bz⟩ := left
      have ai := before_active p.1 mi pi hz (Nat.lt_trans lt bz)
      exact .inr ⟨d,c,m,⟨_,ai,lt⟩,⟨_,hz,bz⟩,right,.inr c.other⟩
  · have right : Inner t (!d) j := by
      apply Classical.byContradiction
      intro no
      apply outside
      refine ⟨wj,fun r z => ?_⟩
      have old := (path.inner p r).mpr z
      rcases nondist d r with rfl|rfl
      · exact left old
      · exact no old
    have first : Before t (!d) j := by
      have dif := m.diff p c.opp (!d)
      have zero := head_zero t (!d)
      exact ⟨_,c.opp,by omega⟩
    refine .inr ⟨!d,c,m,first,right,?_,?_⟩
    · rwa [Bool.not_not]
    · rw [Bool.not_not]; exact c.exception clean m right left

end Critical

theorem reduce (enough : Near.radius + 3 ≤ a) (hi : 6 ≤ mu root)
    (meet : Encounter ((geometry a b le).Exterior root)) :
    (∃ u, Standard u ∧ Clean u ∧ 6 ≤ mu u ∧ Separated u) ∨
    (∃ s e t d r j, (geometry a b le).Exterior root s ∧ Insertion s e t d r j) := by
  obtain ⟨s,e,t,d,ps,pt,m,neg,ways⟩ := obstruction
    (fun _ z => z.1.1) (fun _ z => z.2.1) meet
  rcases ways with ⟨act,wrong,l⟩|⟨c,j,h⟩
  · exact False.elim ((no_bad_order enough hi pt
      (opposite l m ps.1.1 pt.1.1 neg act)) wrong)
  obtain ⟨u,path⟩ := c.opening
  have clean := clean_after enough hi pt path.result.ok path.go path.back
  rcases c.split h (outside_clean enough hi pt) path clean with sep|⟨r,ins⟩
  · have large := Marked.high (pt.1.2.2.trans (.edge pt.1.1 path.result.ok path.go)) hi
    exact .inl ⟨u,path.result,clean,large,sep⟩
  · exact .inr ⟨_,_,_,_,_,_,ps,ins⟩

end Qwe.Rauzy.Return
