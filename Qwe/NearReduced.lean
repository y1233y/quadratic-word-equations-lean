import Qwe.WideResult
import Qwe.NearGrouped
import Qwe.NearCanonical
import Qwe.CollectGroups
import Qwe.NearUniform

namespace Qwe.Rauzy.Near
open Marked

theorem canonical_sign (n : Nat) : ∀ x ∈ canonical n, x.sign = false := by
  intro x mem
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp mem
  rfl

theorem collection : CollectReduced canonical 16 := by
  intro s i j v cl sh clique
  obtain ⟨x,z,u,q,w,eq,form,pu,pv,pw,_⟩ := groups_of_clique v cl sh clique
  obtain ⟨t,l,vt,normal',pos,p,r⟩ := collect_groups (eq.proper v) form pu pv pw
  obtain ⟨y,e,h⟩ := canonical_normal vt normal' pos
  exact ⟨y,z,l.length,e.proper vt,h,canonical_sign _,by simp [canonical],
    ((eq.cost.trans p).trans e.cost).mono (by decide),
    ((e.symm.cost.trans r).trans eq.symm.cost).mono (by decide)⟩

/-- The quadratic count already suffices for the advertised exponent. -/
theorem wide_proposition11 : ∃ C, Proposition11 C :=
  Marked.wide_bound basis collection

end Qwe.Rauzy.Near
