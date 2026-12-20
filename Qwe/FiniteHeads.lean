import Qwe.FiniteLift
import Qwe.FiniteInput
import Qwe.FiniteCondition

/-! When both original heads are retained, their negativity is a
property of the projection itself. -/
namespace Qwe.Rauzy.Finite

variable {s t : State} {p : Local.Row} {n : Nat}

theorem lower (v : Valid s) (d : Distinct s) : 2 ≤ s.1.length := by
  obtain ⟨x,y,u,w,left,right,diff⟩ := d
  change names s.1 = x::u at left
  change names s.2 = y::w at right
  have ymem : y ∈ names s.1 := v.2.mem_iff.mpr (by rw [right]; exact List.mem_cons_self)
  rw [left] at ymem
  have len := List.length_pos_of_mem ((List.mem_cons.mp ymem).resolve_left (Ne.symm diff))
  have eq := congrArg List.length left
  simp [names] at eq
  omega

private theorem keep_sign {k : Nat → Bool} {u : Row} {i : Nat}
    (nd : (names u).Nodup) (h : i ∈ names u) (ki : k i = true) :
    signAt (u.filter fun x => k x.name) i = signAt u i := by
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp h
  have nd' : (names (u.filter fun c => k c.name)).Nodup :=
    nd.sublist (List.filter_sublist.map _)
  exact (signAt_mem nd' (List.mem_filter.mpr ⟨hx,ki⟩)).trans (signAt_mem nd hx).symm

theorem projected_negative (v : Valid s) (h : BothNegative s)
    (proj : Marked.Projects s t) : BothNegative t := by
  obtain ⟨k,_,⟨x,u,top,kx⟩,⟨y,w,bot,ky⟩,model⟩ := proj
  have mx : x.name ∈ names s.1 := by rw [top]; exact List.mem_cons_self
  have my : y.name ∈ names s.2 := by rw [bot]; exact List.mem_cons_self
  let r := restrictTo k s
  have eq : Bare r t := by rw [Bare,show blank r = blank t from model.blank_restrict]; exact .refl _
  have neg : BothNegative r := by
    have left : (names r.1).headD 0 = x.name := by simp [r,restrictTo,top,kx,names]
    have right : (names r.2).headD 0 = y.name := by simp [r,restrictTo,bot,ky,names]
    have l : (names s.1).headD 0 = x.name := by rw [top]; rfl
    have b : (names s.2).headD 0 = y.name := by rw [bot]; rfl
    rw [BothNegative,left,right]
    rw [BothNegative,l,b] at h
    simp only [r,restrictTo,Negative.negative,forget,strip,
      keep_sign v.1 mx kx,keep_sign (v.2.nodup v.1) (v.2.mem_iff.mp mx) kx,
      keep_sign v.1 (v.2.mem_iff.mpr my) ky,keep_sign (v.2.nodup v.1) my ky]
    exact h
  have back : Bare t r := Equivalent.symm eq
  exact eq.bothNegative (back.valid model.valid) (back.distinct model.distinct) neg

end Qwe.Rauzy.Finite
