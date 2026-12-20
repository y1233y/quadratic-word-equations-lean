import Qwe.PaperReturnBlocks

/-! Identify the last R insertion via Lemma 32 and apply the general
two alternatives of Lemma 34 to the state preceding that insertion. -/
namespace Qwe.Rauzy
namespace Return.Paper
open Marked

variable {s t u : State} {d : Bool} {e : Act}

/-- Step 3. The initial string moves intact. The order of the internal
and top-only blocks first forces x to be internal. If the loser becomes negative,
x and y would travel in the same order in both gaps. -/
theorem order_at_entry {a b : Nat} {le : a ≤ b} {root : State}
    (enough : Near.radius + 3 ≤ a) (hi : 6 ≤ mu root)
    (ex : (geometry a b le).Exterior root s) (opp : Active s (head s (!d))) :
    ¬BadOrder s d := by
  rintro ⟨i,j,mi,mj,ni,nj,first,lt,⟨k,hk,after⟩,wrong⟩
  have p := ex.1.1
  have ii : Mark s i := ⟨mi,ni⟩
  have jj : Mark s j := ⟨mj,nj⟩
  have two : k ≠ head s (!d) := by
    intro e
    rw [e,head_zero] at after
    omega
  obtain ⟨t,path⟩ := normalize p opp ⟨_,hk,two⟩
  have ji : Internal s j := by
    refine ⟨jj,fun r => ?_⟩
    rcases nondist d r with rfl|rfl
    · exact ⟨_,hk,first _ hk⟩
    · exact ⟨_,hk,after⟩
  have ok := lemma32 enough p (Marked.high ex.1.2.2 hi) ex.2.2.1 ex.2.2.2 ⟨_,ji⟩ path
  have J : Internal t j := ⟨path.mark p jj,fun r => (path.inner p r).mp (ji.2 r)⟩
  have gap : Interval s d i j :=
    ⟨lt,fun _ act => iff_of_true (Nat.lt_trans lt (first _ act)) (first _ act)⟩
  have top := path.interval p gap
  have I := path.mark p ii
  rcases wrong with out|near
  · have left := (path.inner p d).mp (show Inner s d i from ⟨_,hk,Nat.lt_trans lt (first _ hk)⟩)
    exact Nat.lt_asymm top.1 (ok.before J I left (fun h => out ((path.inner p (!d)).mpr h)))
  · have bot : Interval s (!d) i j := by
      refine ⟨by omega,fun r hr => ?_⟩
      have neq := jj.diff p hr (!d)
      omega
    have inside := ok.initial I.mem (fun h => I.ne path.result.ok h rfl) J top
    exact Nat.lt_asymm (path.interval p bot).1 (ok.opposite inside J top.1)

/-- The whole internal block ends in x in the lower row. The positive
loser y immediately follows x there. This rules out any further member
of that gap, also after standardization. -/
theorem bottom_last (c : Critical s e t d) (path : Standardized t u d) (ok : Blocks u) :
    ∀ j, Internal t j → j ≠ e.2.winner → Interval u (!d) j e.2.winner := by
  intro j hj ne
  have p := c.finish
  have wi : Internal u e.2.winner :=
    ⟨path.mark p c.winner,fun r => (path.inner p r).mp (c.inside r)⟩
  have ji : Internal u j :=
    ⟨path.mark p hj.1,fun r => (path.inner p r).mp (hj.2 r)⟩
  rcases Nat.lt_or_gt_of_ne (different path.result.ok.1 (!d) ji.1.mem wi.1.mem ne) with l|l
  · exact ok.sameGap ji wi l
  · have no : ¬Interval t (!d) e.2.winner j := by
      intro hit
      have := c.near
      have := hit.1
      have := (hit.2 _ c.active).mp (by omega)
      omega
    exact False.elim ((path.guard p c.winner hj.1 c.rows.win_head no) (ok.sameGap wi ji l))

/-- Reversal puts x first in the upper block. Its rotated initial
string occupies the end of the gap, so every internal name was in
the initial negative string at F. -/
theorem internal_initial (c : Critical s e t d) (path : Standardized t u d) (ok : Blocks u) :
    ∀ j, Internal t j → First t (Active t) d j := by
  have last := bottom_last c path ok
  have p := c.finish
  have wi : Internal u e.2.winner :=
    ⟨path.mark p c.winner,fun r => (path.inner p r).mp (c.inside r)⟩
  have first := head_first c.rows c.step c.start.1 c.negative
  intro j hj
  by_cases eq : j = e.2.winner
  · rwa [eq]
  have ji : Internal u j :=
    ⟨path.mark p hj.1,fun r => (path.inner p r).mp (hj.2 r)⟩
  have lt := ok.opposite ji wi (last j hj eq).1
  rw [Bool.not_not] at lt
  have gap := ok.sameGap wi ji lt
  have old : Interval t d e.2.winner j :=
    Classical.byContradiction fun no => path.guard p c.winner hj.1 c.rows.win_head no gap
  exact fun i hi => (old.2 i hi).mp (first i hi)

/-- A top-only name cannot lie between two members of K. -/
theorem top_initial (c : Critical s e t d) (no : ∀ r j, ¬Insertion s e t d r j) :
    ∀ j, Mark t j → Inner t d j → ¬Inner t (!d) j → First t (Active t) d j := by
  intro j m left right i hi
  have diff := m.diff c.finish hi d
  apply Nat.lt_of_le_of_ne _ diff
  exact Nat.le_of_not_gt fun lt => no d j ⟨c,m,⟨i,hi,lt⟩,left,right,.inr c.other⟩

/-- A bottom-only name would give the row-exchanged insertion, including
the apparent exception handled by the four-letter CdaB test. -/
theorem bottom_empty (c : Critical s e t d) (clean : Clean t)
    (no : ∀ r j, ¬Insertion s e t d r j) :
    ∀ j, Mark t j → Inner t (!d) j → Inner t d j := by
  intro j m right
  apply Classical.byContradiction
  intro left
  have first : Before t (!d) j := by
    have dif := m.diff c.finish c.opp (!d)
    have zero := head_zero t (!d)
    exact ⟨_,c.opp,by omega⟩
  apply no (!d) j
  refine ⟨c,m,first,right,?_,?_⟩
  · rwa [Bool.not_not]
  · rw [Bool.not_not]; exact c.exception clean m right left

/-- Combine the internal block, T₀, B₀ and the empty outside set
before constructing the condition A witness at the previous state. -/
theorem negative_initial (c : Critical s e t d) (clean : Clean t)
    (path : Standardized t u d) (ok : Blocks u) (no : ∀ r j, ¬Insertion s e t d r j) :
    ∀ j, Mark t j → First t (Active t) d j := by
  have inside := internal_initial c path ok
  have top := top_initial c no
  have bottom := bottom_empty c clean no
  intro j m
  by_cases right : Inner t (!d) j
  · have left := bottom j m right
    refine inside j ⟨m,fun r => ?_⟩
    rcases nondist d r with rfl|rfl
    · exact left
    · exact right
  · apply top j m _ right
    apply Classical.byContradiction
    intro left
    apply ok.empty j
    refine ⟨path.mark c.finish m,fun r z => ?_⟩
    have old := (path.inner c.finish r).mpr z
    rcases nondist d r with rfl|rfl
    · exact left old
    · exact right old

theorem witness (c : Critical s e t d)
    (order : ∀ j, Mark t j → First t (Active t) d j) : conditionA s := by
  apply condition_of_initial c.start c.step c.rows c.lost
  intro j mj nj i mi pi
  have m : Mark t j := ⟨mj,nj⟩
  have diff := different c.finish.1 d mj mi (by
    rintro rfl
    exact Bool.noConfusion (nj.symm.trans pi))
  apply Nat.lt_of_le_of_ne _ diff
  apply Nat.le_of_not_gt
  intro lt
  have pre := order j m
  have ai := before_active c.finish.1 mi pi c.active (Nat.lt_trans lt (pre _ c.active))
  exact Nat.lt_asymm lt (pre i ai)

theorem absent {a b : Nat} (le : a ≤ b) (ha : threshold ≤ a)
    {root : State} (high : 6 ≤ mu root) :
    ¬ Encounter ((geometry a b le).Exterior root) := by
  intro meet
  unfold threshold radius at ha
  have h : Near.radius + 3 ≤ a := by omega
  obtain ⟨s,e,t,d,ps,pt,m,neg,ways⟩ := entry_cases (fun _ z => z.1.1) meet
  rcases ways with ⟨act,wrong,l⟩|c
  · exact False.elim ((order_at_entry h high pt
      (opposite l m ps.1.1 pt.1.1 neg act)) wrong)
  obtain ⟨u,path⟩ := c.opening
  have block := lemma32 h c.finish (Marked.high pt.1.2.2 high) pt.2.2.1 pt.2.2.2
    ⟨_,c.winner,c.inside⟩ path
  apply ps.2.1
  apply witness c
  apply negative_initial c (outside_clean h high pt) path block
  intro r j i
  obtain ⟨z,p,f,go,back⟩ := (Induced.lemma34 i.diagram).resolve_left
    (Induced.no_small (outside_clean h high ps) r)
  have bound : Induced.pathCost 6 * s.1.length ≤ a * s.1.length :=
    Nat.mul_le_mul_right _ (by omega)
  exact ps.2.2.1 ⟨_,p,f,go.mono bound,back.mono bound⟩
end Return.Paper

namespace Marked

theorem paper_exclude_entry {a b : Nat} (le : a ≤ b) (ha : Return.threshold ≤ a) :
    (geometry a b le).ExcludeEntry :=
  fun _ hi => Return.Paper.absent le ha hi

theorem paper_lemma21 {a b : Nat} (le : a ≤ b) (ha : Return.threshold ≤ a) :
    (geometry a b le).NoReturn :=
  Geometry.noReturn (paper_exclude_entry le ha)

theorem paper_lemma21_path {a b : Nat} (le : a ≤ b) (ha : Return.threshold ≤ a)
    {root s t : State} {as : List Act} (hi : 6 ≤ mu root)
    (p : Along ((geometry a b le).Exterior root) s as t) :
    Negative.NoReturn (as.map Prod.snd) ∧
    (∀ x ∈ Negative.rLosers (as.map Prod.snd), ¬Active t x ∧ ∀ d, x ≠ Return.head t d) ∧
    Negative.rCount (as.map Prod.snd) ≤ s.1.length ∧
    Negative.negWins (as.map Prod.snd) ≤ 3 * s.1.length := by
  have no := Return.Paper.absent le ha hi
  have nr := noReturn_of_noEncounter p (fun _ ex => ex.1.1) no
  have v := p.start.1.1.1
  refine ⟨nr,Return.final_heads p (fun _ ex => ex.1.1) no,?_⟩
  simpa [forget,strip,names] using Negative.noReturn_bound (p.path.forget v) v nr
end Marked
end Qwe.Rauzy
