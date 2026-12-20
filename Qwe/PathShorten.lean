import Qwe.PathBudget
import Qwe.Restrict

/-! Use the first common component until a new common prefix is produced.
The number of calls of Proposition 11 is charged to the same potential
that will be used across size decreases. -/
namespace Qwe.Rauzy

variable {s t u : State} {as : List Act} {a : Act}
  {m : Signed.Eqn} {sys : Signed.Sys} {k n C : Nat}

theorem Stable.budget (h : Stable s t) (prop : Proposition11 C) (p : Path s as t)
    (v : Valid s) (d : Distinct s) (bal : Signed.Balanced (unpack s m :: sys)) :
    ∃ l, Signed.Derivation (unpack s m :: sys) (unpack t m :: sys) l ∧ l ≤ C * s.1.length^12 := by
  obtain ⟨k,hk,cap,cm,min⟩ := first_component v d
  obtain ⟨bs,r,eq1,eq2⟩ := p.restrict v d hk cap cm
  have i : Irred (front t k) := front_irred fun j hj lt c =>
    min j hj lt (h j hj (by omega) c)
  exact restricted_budget prop v d hk cm r i (by simp [rest,eq1,eq2]) bal

theorem Path.budget {s t : State} {as : List Act} (p : Path s as t) (prop : Proposition11 C)
    (v : Valid s) (d : Distinct s) (bal : Signed.Balanced (unpack s m :: sys)) :
    ∃ l, Signed.Derivation (unpack s m :: sys) (unpack t m :: sys) l ∧
      l ≤ (fuel s - fuel t + 1) * (C * s.1.length^12 + 1) := by
  rcases p.splitCommon v with st | ⟨u,w,bs,cs,b,before,step,after,st,k,_,cap,lost,gain⟩
  · obtain ⟨l,der,le⟩ := st.budget prop p v d bal
    refine ⟨l,der,?_⟩
    rw [Nat.succ_mul]
    omega
  · have vu := before.valid v
    have vw := step.valid vu
    have xu := before.balanced bal
    have cut := step.fuel_lt vu cap lost gain
    have decr := before.fuel_le v
    have lt : fuel w < fuel s := by omega
    have end_le := after.fuel_le vw
    obtain ⟨l,der,le⟩ := st.budget prop before v d bal
    obtain ⟨j,last,bound⟩ := after.budget prop vw step.distinct ((step.block m).balanced xu)
    have same := (before.append (.cons step (.nil _))).length
    rw [←same] at bound
    refine ⟨_,der.trans (.step ((step.block m).piece xu) last),?_⟩
    have more := Nat.mul_le_mul_right (C * s.1.length^12 + 1)
      (show fuel w - fuel t + 1 + 1 ≤ fuel s - fuel t + 1 by omega)
    rw [Nat.succ_mul] at more
    omega
termination_by fuel s
decreasing_by exact lt
end Qwe.Rauzy
