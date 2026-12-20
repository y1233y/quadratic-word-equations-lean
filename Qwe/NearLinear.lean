import Qwe.NearFixed

/-! Lemma 20. In the original geometry, six times the row size
bounds the number of representatives for the entire component. -/
namespace Qwe.Rauzy.Marked
open Diagram Near Select Promote
variable {a b : Nat} {le : a ≤ b}

theorem linear_pool_using {K : Nat} {P : State → Prop} (order : OrderRule le K P) (choose : FramePool)
    (prep : Preparation le K P)
    {root : State} (start : Start root) (hi : 6 ≤ mu root) :
    ∃ pool : List State, pool.length ≤ 6 * root.1.length ∧
      ∀ s, Region root s → (geometry a b le).X s → ¬(geometry a b le).Yplus s →
        ∃ q ∈ pool, Cost ((K + 357) * root.1.length) s q ∧
          Cost ((K + 357) * root.1.length) q s := by
  obtain ⟨r,len,m,d⟩ := frame_ok start.1.1 start.1.2.1
  have result := lemma20_frame_using le order choose prep r (Indexed.of_labelled d start.2) hi
  rw [len,Nat.mul_div_cancel_left _ (by decide : 0 < 2)] at result
  obtain ⟨pool,size,hit⟩ := result
  refine ⟨pool,size,?_⟩
  intro s reg x y
  obtain ⟨n,ds⟩ := reg.2.2.fixed d
  have trip := hit s reg.1 n ds x y
  rw [reg.2.1] at trip
  exact trip

theorem linear_pool (budget : fiveCost + 12 + prepCost a ≤ b)
    {root : State} (start : Start root) (hi : 6 ≤ mu root) :
    ∃ pool : List State, pool.length ≤ 6 * root.1.length ∧
      ∀ s, Region root s → (geometry a b le).X s → ¬(geometry a b le).Yplus s →
        ∃ q ∈ pool, Cost ((prepCost a + 357) * root.1.length) s q ∧
          Cost ((prepCost a + 357) * root.1.length) q s :=
  linear_pool_using (le := le) (fun c _ e v cl sh r _ _ => clique_of_embedding c e v cl sh r) (fun r i => anchor_pool r i) (usual_preparation budget) start hi

theorem lemma20 (le : a ≤ b) (budget : fiveCost + 12 + prepCost a ≤ b) :
    (geometry a b le).Representatives (prepCost a + 357) := by
  intro root start hi
  obtain ⟨pool,size,hit⟩ := linear_pool (le := le) budget start hi
  exact ⟨pool,Nat.le_trans size (Nat.mul_le_mul_right _ (by omega)),hit⟩

/-- The original assembly of Lemmas 17 to 21, with all inputs supplied. -/
theorem complete :
    (∃ C, Proposition11 C) ∧ (∃ L, CertificateBound L 15) :=
  main_after_19 Plain.dayManea ⟨_,lemma20 radius_order (Nat.le_refl _)⟩
    (exclude_entry radius_order (Nat.le_refl _))

end Qwe.Rauzy.Marked
