import Qwe.PaperNoParallel
import Qwe.PaperPointPool
import Qwe.PaperChordOrder
import Qwe.NearLinear

/-!
The linear version of Lemma 20. Fix the common start on *its own*
cycle, with at most two choices across the whole frame. No exchange
of the roles of the common start and the finish of Z is used.
-/
namespace Qwe.Rauzy.Near
open Diagram Marked
variable {F : Frame}

/-- One point per nonroot cycle suffices. When the two points are
connected, choose the same point twice. In the absence of any
Z-configuration the obligation is empty. -/
theorem cycle_choices (r : Regular F) :
    ∃ p q, ∀ s m, Proper s → blank s = normal true (canonWord F true) →
       Displays F m s → ∃ t, (t = p ∨ t = q) ∧ Connected F (pin m false) t := by
  by_cases hit : ∃ s, Displayed F true (canonWord F true) s
  case neg =>
    exact ⟨F.root,F.root,fun s m v h d => False.elim (hit ⟨s,v,h,m,d⟩)⟩
  obtain ⟨s,v,h,m,d⟩ := hit
  classical
  let p := initial m F.root s.1
  obtain ⟨q,_,all⟩ := one_free_cycle (p := p) r v d h (fun _ => rfl)
  refine ⟨p,if Connected F F.root q ∨ Connected F p q then p else q,?_⟩
  intro t n _ g e
  have facts := normal_free g e r
  have mem := facts.1
  have out := facts.2.2.2.1
  rw [(normal_start g n F.root).1] at mem out
  rcases all _ mem with rt|⟨_,path⟩|path
  · exact False.elim (out rt)
  · exact ⟨p,.inl rfl,path.symm⟩
  by_cases same : Connected F F.root q ∨ Connected F p q
  · rcases same with root|onp
    · exact False.elim (out (root.trans path))
    exact ⟨p,.inl rfl,(onp.trans path).symm⟩
  exact ⟨q,.inr (by simp [same]),path.symm⟩

theorem paper_pool (r : Regular F) (idx : Indexed F) :
    ∃ pool : List State, pool.length = 3 * F.points.length ∧
      ∀ z s, Displayed F z (canonWord F z) s →
        ∃ w ∈ pool, Proper w ∧ blank w = normal z (canonWord F z) ∧
          Cost (fare F) s w ∧ Cost (fare F) w s := by
  obtain ⟨p,q,choose⟩ := cycle_choices r
  obtain ⟨a,la,ha⟩ := cycle_both r (canonWord F) p
  obtain ⟨b,lb,hb⟩ := cycle_pool r true (canonWord F true) q
  refine ⟨a ++ b,by rw [List.length_append,la,lb]; omega,?_⟩
  rintro (_|_) s ⟨v,h,m,d⟩
  · have self := (Equivalent.refl s).cost.mono (Nat.zero_le (fare F))
    exact ⟨s,List.mem_append_left _ (ha false s ⟨v,h,m,d,by simp⟩),v,h,self,self⟩
  obtain ⟨y,choice,along⟩ := choose s m v h d
  obtain ⟨t,n,l,vt,g,plus,dt,eq,f,k⟩ :=
    navigate_along (mobile r idx) r v h (canonical_sign _) d along
  obtain ⟨w,o,e,form,dw,keep⟩ := canonical_pinned vt g plus dt
  rw [word_size g dt] at form
  have vw := e.proper vt
  have start : initial o F.root w.1 = y :=
    (normal_start form o F.root).1.trans ((keep false).trans eq)
  refine ⟨w,?_,vw,form,f.equiv (.refl _) e,k.equiv e (.refl _)⟩
  rcases choice with rfl|rfl
  · exact List.mem_append_left _ (ha true w ⟨vw,form,o,dw,fun _ => start⟩)
  exact List.mem_append_right _ (hb w ⟨vw,form,o,dw,fun _ => start⟩)

end Qwe.Rauzy.Near

namespace Qwe.Rauzy.Marked
open Near
variable {a b : Nat}

def paperPrepCost (a : Nat) := a + PaperChord.fourCost

/-- In the second alternative of Proposition 25 the tails are empty.
The return path rules out the first alternative. -/
theorem four_preparation (le : a ≤ b) (large : fiveCost + 12 ≤ a)
    (budget : a + 1 + paperPrepCost a ≤ b) : Preparation le (paperPrepCost a) PaperChord.TwoNegative := by
  intro s v hi x y
  obtain ⟨z,vz,f,go,back⟩ := x
  change Cost (a*s.1.length) s z at go
  change Cost (a*s.1.length) z s at back
  have highZ := high (.edge v vz go) hi
  obtain ⟨t,_,_,out,ret,vt,choice,lg,lr⟩ := PaperChord.proposition25 vz highZ f
  have len := length go
  rw [←len] at lg lr
  have first : Cost (paperPrepCost a*s.1.length) s t :=
    (go.trans (Cost.of_path out)).mono (by rw [paperPrepCost,Nat.add_mul]; omega)
  have last : Cost (paperPrepCost a*s.1.length) t s :=
    ((Cost.of_path ret).trans back).mono (by rw [paperPrepCost,Nat.add_mul]; omega)
  have far : Far t := by
    rintro ⟨u,vu,m,p⟩
    rw [←length first] at p
    exact y ⟨_,vu,m,(p.trans last).mono (by
      change _ ≤ b * s.1.length
      rw [←Nat.add_mul]
      exact Nat.mul_le_mul_right _ (by omega))⟩
  rcases choice with marked|⟨clear,two⟩
  · exact False.elim (y ⟨_,vt,marked,last.mono (Nat.mul_le_mul_right _ (by change _ ≤ b; omega))⟩)
  obtain ⟨i,j,sh⟩ := clear.base
  exact ⟨t,i,j,⟨vt,high (.edge v vt first) hi,far,clear.cl,sh⟩,two,first,last⟩

/-- Lemma 38 is applied to the contracted state u itself. -/
theorem order_after_transport (le : a ≤ b) (large : fiveCost + 12 ≤ a)
    (budget : a + 1 + paperPrepCost a ≤ b) : OrderRule le (paperPrepCost a) PaperChord.TwoNegative := by
  intro u t i j f l n _ _ _ v cl sh r hi excluded
  have far : Far u := by
    rintro ⟨z,vz,q,c⟩
    exact excluded budget ⟨z,vz,q,c.mono (Nat.mul_le_mul_right _ large)⟩
  have ctx : Context u i j := ⟨v,hi,far,cl,sh⟩
  have two : ∀ x y, Promote.Shape u x y → OnlyBC u x y :=
    fun _ _ p => PaperChord.opposite_sides v hi far cl p r
  have ord := PaperChord.ordered v hi far cl two
  have view : View u i j := ⟨v,cl,sh,ord,ctx.triple_of_order ord⟩
  exact clique_reduced view r (two i j sh)

theorem paper_lemma20 (le : a ≤ b) (large : fiveCost + 12 ≤ a)
    (budget : a + 1 + paperPrepCost a ≤ b) :
    (geometry a b le).Representatives (paperPrepCost a + 357) := by
  intro root start hi
  obtain ⟨pool,size,hit⟩ :=
    linear_pool_using (le := le) (order_after_transport le large budget)
      (fun r i => paper_pool r i) (four_preparation le large budget) start hi
  exact ⟨pool,Nat.le_trans size (Nat.mul_le_mul_right _ (by omega)),hit⟩

end Qwe.Rauzy.Marked
