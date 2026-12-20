import Qwe.PaperMarkerLift
import Qwe.PaperMarkerLists

/-! §14.1. Delete B and C after emptying their lists. Lift the
positive rotations of Lemma 36 and insert a five-name reversal
before an A-to-D transfer if the desired orientation differs. -/
namespace Qwe.Rauzy.Near.Five
open Marked Markers Chains.Distribution

variable {s : State} {X Y : Lists} {i j k n : Nat} {e f : Bool}

def keep (i : Nat) := decide (i ≠ 2 ∧ i ≠ 3)
def live (s : State) := (names s.1).filter keep

private theorem heads (frm : MarkerFrame s) (v : Proper s) :
    0 ∈ live s ∧ 4 ∈ live s := by
  obtain ⟨x,l,h,e⟩ := frm.topHead
  obtain ⟨y,r,q,f⟩ := frm.bottomHead
  have a : 0 ∈ names s.1 := List.mem_map.mpr ⟨x,by rw [h]; simp,congrArg Cell.name e⟩
  have b : 4 ∈ names s.1 :=
    v.1.2.mem_iff.mpr (List.mem_map.mpr ⟨y,by rw [q]; simp,congrArg Cell.name f⟩)
  exact ⟨List.mem_filter.mpr ⟨a,rfl⟩,List.mem_filter.mpr ⟨b,rfl⟩⟩

theorem positive_projection (frm : MarkerFrame s) (v : Proper s)
    (hi : i ∈ live s) (n : 0 ≠ i) :
    Quick s 3 0 false i false ∧ Quick s 3 i false 0 false := by
  obtain ⟨mi,ki⟩ := List.mem_filter.mp hi
  obtain ⟨n₂,n₃⟩ := of_decide_eq_true ki
  obtain ⟨x,y,z,q,r,l,hs,x0,sx,yi,sy,lx,sl,_⟩ := frm.rotate v mi (Ne.symm n) n₂ n₃
  obtain ⟨d,t,h,d4⟩ := frm.bottomHead
  have ru : Plus.Ready keep s.1 := ⟨x,l,congrArg Prod.fst hs,by rw [x0]; rfl⟩
  have rd : Plus.Ready keep s.2 := ⟨d,t,h,by rw [show d.name = 4 from congrArg Cell.name d4]; rfl⟩
  obtain ⟨u,g,m⟩ := Projection.project keep v.1 v.2.1 ru rd
  let row (b) (l : Row) := ((l.filter (fun x => keep x.name)).map blankCell).map (stamp b)
  have a : u.1 = row false s.1 :=
    (restore_labels _ _ m.topLabels).symm.trans
      (congrArg (List.map (stamp false)) (congrArg Prod.fst m.blank_restrict).symm)
  have b : u.2 = row true s.2 :=
    (restore_labels _ _ m.bottomLabels).symm.trans
      (congrArg (List.map (stamp true)) (congrArg Prod.snd m.blank_restrict).symm)
  have sign : signAt u.1 i = false := by
    obtain ⟨c,hc,ec⟩ := List.mem_map.mp (show i ∈ names u.1 by rw [m.left]; exact hi)
    rw [←ec,signAt_mem m.valid.1 hc]
    rw [a] at hc
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hc
    obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hv
    exact frm.upper w (List.mem_filter.mp hw).1
  let mk b c := stamp b (blankCell c)
  have pair : u = (mk false x :: row false l,
      (row true q ++ mk true y :: row true r) ++ [mk true z]) := by
    have kx : keep x.name = true := by rw [x0]; rfl
    have ky : keep y.name = true := by rw [yi]; exact ki
    have kz : keep z.name = true := by rw [lx,x0]; rfl
    apply Prod.ext
    · rw [a,hs]; simp [row,mk,kx]
    rw [b,hs]; simp [row,mk,kz,ky]
  have quick : Quick u 2 0 false i false ∧ Quick u 2 i false 0 false := by
    rw [pair]
    rw [pair] at sign
    have ok := quick_star (pair ▸ m.valid) (show (mk true z).name = (mk false x).name from lx)
      (show (mk true z).sign = (mk false x).sign from sl)
      (by change signAt _ y.name = y.sign; rw [yi,sy]; exact sign)
    simpa only [mk,stamp,blankCell,x0,sx,yi,sy] using ok
  have big : Valid (expandState g u) := by rw [m.exactRows]; exact v.1
  rw [←m.exactRows]
  exact ⟨quick_expand big quick.1,quick_expand big quick.2⟩

def ports (s : State) : Graph := fun i e j f =>
  i ∈ live s ∧ j ∈ live s ∧ i ≠ j ∧
    (Quick s 3 i e j f ∨ (i = 0 ∧ e = false ∧ j = 4 ∧ f = true))

theorem hub (frm : MarkerFrame s) (v : Proper s) : Hub (ports s) (live s) := by
  obtain ⟨a,b⟩ := heads frm v
  exact ⟨fun h => ⟨h.1,h.2.1,h.2.2.1⟩,a,b,
    fun _ m n => ⟨a,m,n,.inl (positive_projection frm v m n).1⟩,
    fun _ m n => ⟨m,a,Ne.symm n,.inl (positive_projection frm v m n).2⟩,
    a,b,by decide,.inr ⟨rfl,rfl,rfl,rfl⟩⟩

private theorem reverse_clean (frm : MarkerFrame s) (v : Proper s) (p : Token)
    (a : Clean (names s.1) (push X 0 p)) :
    Clean (names s.1) (push X 0 (p.1,!p.2)) := by
  have m := (List.mem_filter.mp (heads frm v).1).1
  have perm := (pop_ids (B := X) v.1.1 m (at_end false p _)).trans
    (pop_ids (B := X) v.1.1 m (at_end false (p.1,!p.2) _)).symm
  refine ⟨?_,perm.nodup a.2⟩
  intro i hi
  have ne : i ≠ 0 := by rintro rfl; contradiction
  simpa [push,ne] using a.1 i hi

theorem realize (frm : MarkerFrame s) (v : Proper s) (M : Kit)
    (a : Clean (names s.1) X) (move : Shift (ports s) X Y) :
    Cost 42 (Cuts.expand M s X) (Cuts.expand M s Y) := by
  cases move with
  | @one B x i j e f c b z edge sg sl =>
    rcases edge.2.2.2 with fast|⟨rfl,rfl,rfl,rfl⟩
    · exact (quick_transfer M v a (.one fast sg sl)).mono (by decide)
    have eq : b = !c := by cases b <;> cases c <;> simp_all
    subst b
    have y := reverse_clean frm v (X := B) (x,c) a
    have arrow := (positive_projection frm v (heads frm v).2 (by decide)).1
    exact (lift_flip frm v M a y).trans (quick_transfer M v y (.one arrow rfl sl))

theorem apply_plan (frm : MarkerFrame s) (v : Proper s) (M : Kit)
    (a : Clean (names s.1) X) (p : Plan (ports s) n X Y) :
    Cost (n*42) (Cuts.expand M s X) (Cuts.expand M s Y) := by
  have sup : Supported (ports s) (names s.1) := fun h =>
    ⟨(List.mem_filter.mp h.1).1,(List.mem_filter.mp h.2.1).1,h.2.2.1⟩
  induction p with
  | idle => exact (Assembly.zero _).mono (Nat.zero_le _)
  | step h _ ih =>
    rw [Nat.succ_mul,Nat.add_comm]
    exact (realize frm v M a h).trans (ih (h.control sup v.1.1 a).1)
end Qwe.Rauzy.Near.Five
