import Qwe.CutPath
import Qwe.ChainsCanonical

/-! §13.1–3. Starting at a contractible state, compress the parallel
pairs, then normalize the variables of the expansion. -/
namespace Qwe.Rauzy.Marked.Cuts

open Diagram Chains.Distribution Markers
variable {s t : State} {F : Frame} {m : Place} {as : List Act}

private theorem occurrence {x : Cell} {u : Row} (m : Place) (r : Point) (h : x ∈ u) :
    ∃ y, (exit m x,y,x.gap) ∈ gaps m r u := by
  induction u with
  | nil => contradiction
  | cons c u ih =>
    rcases List.mem_cons.mp h with rfl | hx
    · exact ⟨_,List.mem_cons_self⟩
    obtain ⟨y,e⟩ := ih hx
    exact ⟨y,List.mem_append_right _ e⟩

theorem encode (d : Displays F m s) (r : Regular F) (idx : Indexed F)
    (valid : Valid s) (ir : Irred s) (clear : T F F.root ≠ B F F.root)
    (free : T F (initial m F.root s.1) ≠ B F (initial m F.root s.1)) :
    ∃ M v A, Code F M s v A ∧ v.1.length = nonparallel F m s.1 ∧
      mass (names v.1) A + v.1.length = s.1.length := by
  obtain ⟨M,l,nd,display,reg,len,parallel,yes⟩ := arrange d r
  have lo := nonparallel_min d r clear
  obtain ⟨v,n,vv,dv,iv,showing,_,_,size,rebuild⟩ := M.contract display reg valid ir
    (by omega) (fun h => clear (parallel _ h)) (fun h => free (parallel _ h))
  obtain ⟨A,matchA,dom,eq⟩ := rebuild.canonical vv valid nd
  have p : (ids (names v.1) A).Perm l := matchA
  have count : mass (names v.1) A = l.length := by
    simpa only [ids,List.length_map,mass] using p.length_eq
  refine ⟨M,v,A,⟨⟨vv,dv,iv⟩,⟨dom,p.symm.nodup nd⟩,
    fun i h => yes i (p.mem_iff.mp h),?_,eq.symm⟩,by omega,by omega⟩
  intro b x hx
  obtain ⟨y,e⟩ := occurrence n (core F).root hx
  exact absent d r idx ((showing.row b).mem_iff.mp e)

/-- A bound for arbitrary labelled frames with at most ten nonparallel
pairs per row. This statement is independent of the choice of frame. -/
def bound := coefficient + 2

private theorem charge (k n : Nat) :
    k * n^2 + 2*n ≤ (k+2) * n^2 := by
  rw [Nat.add_mul]
  apply Nat.add_le_add_left
  apply Nat.mul_le_mul_left
  cases n with
  | zero => exact Nat.zero_le _
  | succ n =>
    rw [Nat.pow_two]
    exact Nat.le_mul_of_pos_left _ (Nat.succ_pos _)

theorem bounded (d : Displays F m s) (r : Regular F) (idx : Indexed F)
    (valid : Valid s) (ds : Distinct s) (p : Path s as t) (it : Irred t)
    (cap : nonparallel F m s.1 ≤ 10) : Cost (bound * s.1.length^2) s t := by
  cases as with
  | nil =>
    cases p
    exact (Assembly.zero _).mono (Nat.zero_le _)
  | cons a as =>
    have clear := path_root_clear d r valid p it
    refine (trim_cost (K := coefficient * s.1.length^2) d r valid ds p it ?_).mono (charge ..)
    intro u w bs vu du iw q len _ first last
    obtain ⟨j,h,free⟩ := first
    obtain ⟨M,v,A,c,size,count⟩ := encode h r idx vu (q.irred vu iw) clear free
    have same : 2 * nonparallel F j u.1 = 2 * nonparallel F m s.1 :=
      (Count.double h r false).symm.trans (Count.double d r false)
    have lo := nonparallel_min h r clear
    rw [←len]
    exact shorten r idx vu du q iw ⟨j,h,free⟩ last c (by omega) (by omega) (by omega)

end Qwe.Rauzy.Marked.Cuts
