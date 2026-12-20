import Qwe.NearPorts
import Qwe.NearFrame
import Qwe.PaperMarkerPositive
import Qwe.PaperMarkerEmpty

/-! Lemma 37. The proof of adjustment first uses the five-name
exchanges, then the positive projection. The older four-name walks
below also give a transfer graph on the full support. -/
namespace Qwe.Rauzy.Near
open Markers Marked Chains.Distribution
variable {s : State} {z : Bool} {u : Row} {X Y : Lists} {L : List Nat}

theorem MarkerFrame.hub (frm : MarkerFrame s) (v : Proper s) :
    Hub (Rapid s) (names s.1) := by
  obtain ⟨x,l,h,e⟩ := frm.topHead
  obtain ⟨y,r,q,f⟩ := frm.bottomHead
  have a : 0 ∈ names s.1 := List.mem_map.mpr ⟨x,by rw [h]; simp,congrArg Cell.name e⟩
  have b : 4 ∈ names s.1 :=
    v.1.2.mem_iff.mpr (List.mem_map.mpr ⟨y,by rw [q]; simp,congrArg Cell.name f⟩)
  obtain ⟨d,eq⟩ := frm.expand_seed v
  have vd : Valid (expandState d seed) := eq.symm ▸ v.1
  have points (i : Nat) (hi : i ∈ names s.1) (n : 0 ≠ i) :
      Rapid s 0 false i false ∧ Rapid s i false 0 false := by
    by_cases b : i = 2
    · rw [←eq,b]; exact ⟨port02 vd,port20 vd⟩
    by_cases c : i = 3
    · rw [←eq,c]; exact ⟨port03 vd,port30 vd⟩
    obtain ⟨x,y,l,q,r,w,hs,x0,sx,yi,sy,lx,sl,live⟩ :=
      frm.rotate v hi (Ne.symm n) b c
    have hs' := star (hs ▸ v.1) lx sl (by rw [yi,sy]; exact live)
    rwa [←hs,x0,sx,yi,sy] at hs'
  exact ⟨supported v,a,b,fun _ m n => (points _ m n).1,
    fun _ m n => (points _ m n).2,eq ▸ port04 vd⟩

theorem hub (v : Proper s) (h : blank s = normal z u) (pos : ∀ x ∈ u, x.sign = false) :
    Hub (Rapid s) (names s.1) :=
  (markerFrame_normal v h pos).hub v

/-- Second assertion of Lemma 37 in common references, with no
condition on the order of the positive names. Keep the same
linear allowance used in the representative count. -/
theorem MarkerFrame.adjust (frm : MarkerFrame s) (M : Kit) (v : Proper s)
    (x : Fits s L X) (y : Fits s L Y) :
    Cost (268 * L.length) (Cuts.expand M s X) (Cuts.expand M s Y) := by
  exact (Five.adjust_lists frm M v x y).mono (by omega)

/-- Application at the final normal form. -/
theorem adjust (M : Kit) (v : Proper s) (h : blank s = normal z u)
    (pos : ∀ x ∈ u, x.sign = false) (x : Fits s L X) (y : Fits s L Y) :
    Cost (268 * L.length) (Cuts.expand M s X) (Cuts.expand M s Y) :=
  (markerFrame_normal v h pos).adjust M v x y

end Qwe.Rauzy.Near
