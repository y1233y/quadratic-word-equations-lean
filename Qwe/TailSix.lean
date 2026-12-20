import Qwe.PromoteEnds
import Qwe.FiveChoiceDefs

/-! With three interior variables before the lower head in the
upper row, at most the last two indices can be the lower head. -/
namespace Qwe.Rauzy.Promote
open Finite Select Inversion

theorem late {s : State} (v : Proper s) (h : Internal s) : 4 ≤ U s (Y s) := by
  obtain ⟨i,j,e,p,a,ni,nj,_⟩ := h
  have x := x_mem v
  have mi := p.one.1.1
  have mj := p.two.1.1
  have me := a.1.1
  have i0 := u_ne mi x p.one.1.2.1
  have e0 := u_ne me x a.1.2.1
  have ei := u_ne me mi ni
  have ej := u_ne me mj nj
  have ij := p.up
  have jy : U s j < U s (Y s) := p.two.2.1
  have ey : U s e < U s (Y s) := a.2.1
  have := u_zero v
  omega

theorem tail6 {p : Local.Row} (v : Proper (state p)) (n : p.length = 6)
    (h : ∃ i j e, Shape (state p) i j ∧ Both (state p) e ∧ e ≠ i ∧ e ≠ j ∧
      Full (mat (state p)) [X (state p),Y (state p),i,j,e]) (_a : ∃ w, Arm (state p) w) :
    p.headD 0 = 5 ∨ p.headD 0 = 6 := by
  have bound := late v h
  obtain ⟨_,_,_,sh,_⟩ := h
  have top : names (state p).1 = [1,2,3,4,5,6] := by
    simp only [state,pair,row_names,indices_top,n]; rfl
  have y := y_mem v
  rw [Mem,top] at y
  rw [U,top] at bound
  have last : Y (state p) = 5 ∨ Y (state p) = 6 := by
    generalize Y (state p) = k at *
    simp only [List.mem_cons,List.not_mem_nil,or_false] at y
    rcases y with rfl|rfl|rfl|rfl|rfl|rfl <;> first | decide | contradiction
  obtain ⟨x,u,rfl⟩ := List.exists_cons_of_ne_nil (show p ≠ [] by rintro rfl; contradiction)
  have pos := nonnegative_of_positive_name v.1 (x := x) List.mem_cons_self sh.second
  change x.natAbs = 5 ∨ x.natAbs = 6 at last
  change x = 5 ∨ x = 6
  omega

end Qwe.Rauzy.Promote
