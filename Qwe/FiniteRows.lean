import Qwe.Local
import Qwe.RootEquiv
import Qwe.SelfProject

/-! Bridge from the finite checks' signed integer rows to ordinary
two-row states. Names are one-based in the finite checks. -/
namespace Qwe.Rauzy.Finite

def cell (x : Int) : Cell := ⟨x.natAbs,decide (x < 0),[]⟩
def pair (u v : Local.Row) : State := (u.map cell,v.map cell)
def state (p : Local.Row) := pair (Local.top p.length) p

@[simp] theorem row_names (u : Local.Row) : names (u.map cell) = u.map Int.natAbs := by
  simp [names,cell,List.map_map,Function.comp_def]

@[simp] theorem indices_top (n : Nat) : (Local.top n).map Int.natAbs = Local.indices n := by
  simp [Local.top,List.map_map,Function.comp_def]

@[simp] theorem size (p : Local.Row) : (state p).1.length = p.length := by
  simp [state,pair,Local.top,Local.indices]

@[simp] theorem blank_pair (u v : Local.Row) : blank (pair u v) = pair u v := by
  simp [pair,blank,blankCell,cell,List.map_map,Function.comp_def]

@[simp] theorem blank_state (p : Local.Row) : blank (state p) = state p := blank_pair ..

end Qwe.Rauzy.Finite

namespace Qwe.Rauzy.Finite

theorem distinct {p : Local.Row} (h : Local.valid p = true) : Distinct (state p) := by
  cases p with
  | nil => simp [Local.valid,Local.firstName] at h
  | cons x u =>
    have gt : 1 < x.natAbs := by
      simp [Local.valid,Local.firstName] at h
      exact h.1
    refine ⟨1,x.natAbs,(List.range u.length).map (fun i => i+2),u.map Int.natAbs,?_,?_,by omega⟩
    · change names ((Local.top (x::u).length).map cell) = _
      simp [Local.indices,List.range_succ_eq_map,List.map_map,Function.comp_def]
    · change names ((x::u).map cell) = _
      rw [row_names]; rfl

end Qwe.Rauzy.Finite
