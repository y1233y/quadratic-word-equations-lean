import Qwe.PaperReturnExpand
import Qwe.ReturnEndpoint

/-! §11.3 and Lemma 32, using the fifteen-name template of the paper.
The proof of the separated case uses the ten alternating cycles, deletion
of empty cells, and the cycle count for expansion of parallel blocks.
 -/
namespace Qwe.Rauzy

namespace Return.Paper
open Marked Select

theorem separated : RankClaim := by
  intro s std clean sep
  obtain ⟨d,u,base⟩ := Template.base_of_separated std clean sep
  have h := groups base
  have vt := h.compact std.ok proper
  have after_delete := h.delete_empty std.ok proper
  have after_expansion := h.parallel_count (pinned base) std.ok proper
  rw [five,mu_eq vt.1 vt.2.1] at after_delete
  rw [mu_eq std.ok.1 std.ok.2.1]
  omega

variable {s t u : State} {d r : Bool} {i j a b : Nat} {le : a ≤ b} {e : Act}

def Internal (s : State) (i : Nat) := Mark s i ∧ ∀ d, Inner s d i

/-- Assertions (1)–(3) of Lemma 32. A gap is specified by the members
of K after it (Interval). In either row, all internal negatives lie
in one gap, and every non-active name before one of them in that gap is itself
an internal negative. Thus they form an initial contiguous block. -/
structure Blocks (s : State) : Prop where
  opposite : ∀ {i j d}, Internal s i → Internal s j → pos s d i < pos s d j →
    pos s (!d) j < pos s (!d) i
  before : ∀ {i j d}, Internal s i → Mark s j → Inner s d j → ¬Inner s (!d) j →
    pos s d i < pos s d j
  empty : ∀ i, ¬Out s i
  sameGap : ∀ {i j d}, Internal s i → Internal s j → pos s d i < pos s d j →
    Interval s d i j
  initial : ∀ {z i d}, Mem s z → ¬Active s z → Internal s i → Interval s d z i → Internal s z

theorem blocks (std : Standard s) (clean : Clean s) (large : 6 ≤ mu s)
    (nonempty : ∃ i, Internal s i) : Blocks s := by
  obtain ⟨x,mx,inner⟩ := nonempty
  refine ⟨?_,?_,fun i out => no_outside std clean mx inner out.1.mem out,?_,?_⟩
  · intro i j d hi hj lt
    exact (std.reverse clean hi.1 hj.1 (hi.2 _) (hj.2 _) lt (hj.2 _)).2
  · intro i j d hi mj inj out
    have ne : j ≠ i := fun h => out (h.symm ▸ hi.2 _)
    have diff := different std.ok.1 d mj.mem hi.1.mem ne
    exact Nat.lt_of_le_of_ne (Nat.le_of_not_gt fun lt =>
      out (std.reverse clean mj hi.1 inj (hi.2 _) lt (hi.2 _)).1) diff.symm
  · intro i j d hi hj lt
    apply Classical.byContradiction
    intro no
    have := separated _ std clean
      (separated_of_guard std clean hi.1 hj.1 hi.2 hj.2 lt no)
    omega
  · intro z i d mz inactive hi rel
    obtain ⟨x,ax,ix⟩ := hi.2 d
    have inside : Inner s d z := ⟨x,ax,Nat.lt_trans rel.1 ix⟩
    have mk : Mark s z := by
      refine ⟨mz,?_⟩
      cases e : Negative.negative (forget s) z
      · have az := full_inner std mz e inside
        exact False.elim (inactive az)
      · exact e
    refine ⟨mk,fun b => ?_⟩
    rcases nondist d b with rfl|rfl
    · exact inside
    · exact (std.reverse clean mk hi.1 inside (hi.2 _) rel.1 (hi.2 _)).1

/-- The tests after standardization only need the two geometric
exclusions, independently of condition A or of an entry history. -/
theorem quiet (enough : Near.radius + 3 ≤ a) (v : Proper s) (hi : 6 ≤ mu s)
    (nx : ¬(geometry a b le).X s) (ny : ¬(geometry a b le).Y s)
    (path : Standardized s t d) : Clean t := by
  have vt := path.result.ok
  have ht := high (.edge v vt path.go) hi
  have exclude : (geometry Near.radius Near.radius (Nat.le_refl _)).X t ∨
      (geometry Near.radius Near.radius (Nat.le_refl _)).Y t → False := by
    have cap : Near.radius * t.1.length + 3*s.1.length ≤ a * s.1.length := by
      rw [←Near.length path.go,←Nat.add_mul]
      exact Nat.mul_le_mul_right _ enough
    rintro (⟨z,vz,h,x,y⟩|⟨z,vz,h,y⟩)
    · exact nx ⟨_,vz,h,(path.go.trans x).mono (by rw [Nat.add_comm]; exact cap),
        (y.trans path.back).mono cap⟩
    · exact ny ⟨_,vz,h,(y.trans path.back).mono cap⟩
  intro r u w perm sub hu hw up down listed
  apply exclude
  cases r
  · obtain ⟨_,pr,h⟩ := Near.ordered_project vt perm (fun {_} m => sub _ m) hu hw up down
    exact Near.local_test _ (Nat.le_refl _) vt ht pr h listed
  · obtain ⟨_,pr,h⟩ := Near.ordered_project (Near.flip vt) perm
      (fun {_} m => vt.1.2.mem_iff.mp (sub _ m)) hu hw up down
    have same : Near.code t.swap u w = Near.code t u w := by simp only [Near.code,Near.swap_sign]
    rw [same] at h
    exact Near.test_swap _ (Nat.le_refl _) vt ht pr h listed

/-- The passage to standard form is arbitrary. The two distinct
members of K at the end are guaranteed by Standardized.result. -/
theorem lemma32 (enough : Near.radius + 3 ≤ a) (v : Proper s) (hi : 6 ≤ mu s)
    (nx : ¬(geometry a b le).X s) (ny : ¬(geometry a b le).Y s)
    (nonempty : ∃ i, Internal s i) (path : Standardized s t d) : Blocks t := by
  obtain ⟨i,mi,h⟩ := nonempty
  exact blocks path.result (quiet enough v hi nx ny path)
    (high (.edge v path.result.ok path.go) hi)
    ⟨i,path.mark v mi,fun b => (path.inner v b).mp (h b)⟩

end Return.Paper
end Qwe.Rauzy
