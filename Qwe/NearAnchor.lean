import Qwe.NearNavigate
import Qwe.NearPinned
import Qwe.NearReduced

/-! Fix one point outside the root cycle once for the entire reduced
frame. When Z occurs either marked endpoint is allowed to hit this point.
This gives three lists, each with at most one state per frame point. -/
namespace Qwe.Rauzy.Near
open Diagram Marked
variable {F : Frame} {s : State} {u : Row} {m : Place}

/-- When the finish of Z is prescribed, the common start determines the state. -/
theorem finish_pool (r : Regular F) (u : Row) (p : Point) :
    ∃ pool : List State, pool.length = F.points.length ∧
      ∀ s, Proper s → blank s = normal true u →
        ∀ m, Displays F m s → pin m true = p → s ∈ pool := by
  classical
  let hit := fun q s => Proper s ∧ blank s = normal true u ∧
    ∃ m, Displays F m s ∧ pin m true = p ∧ initial m F.root s.1 = q
  let pick := fun q => if h : ∃ s, hit q s then Classical.choose h else ([],[])
  refine ⟨F.points.map pick,List.length_map _,?_⟩
  intro s v h m d e
  let q := initial m F.root s.1
  have some : ∃ t, hit q t := ⟨s,v,h,m,d,e,rfl⟩
  have get : hit q (pick q) := by
    simp only [pick,dite_eq_left some]; exact Classical.choose_spec some
  obtain ⟨v',h',n,g,e',i⟩ := get
  exact List.mem_map.mpr ⟨_,(normal_free h d r).1,normal_unique r v' g d h' h
    (fun _ => i) (e'.trans e.symm)⟩

def canonWord (F : Frame) (z : Bool) := canonical (wordSize F z)

theorem anchor_pool (r : Regular F) (idx : Indexed F) :
    ∃ pool : List State, pool.length = 3 * F.points.length ∧
      ∀ z s, Displayed F z (canonWord F z) s →
        ∃ w ∈ pool, Proper w ∧ blank w = normal z (canonWord F z) ∧
          Cost (fare F) s w ∧ Cost (fare F) w s := by
  have choice : ∃ p, (∃ q ∈ F.points, ¬Connected F F.root q) →
      p ∈ F.points ∧ ¬Connected F F.root p := by
    by_cases hit : ∃ q ∈ F.points, ¬Connected F F.root q
    · obtain ⟨p,a⟩ := hit
      exact ⟨p,fun _ => a⟩
    exact ⟨F.root,fun h => False.elim (hit h)⟩
  obtain ⟨p,fix⟩ := choice
  obtain ⟨a,la,ha⟩ := normal_both r (canonWord F) p
  obtain ⟨b,lb,hb⟩ := finish_pool r (canonWord F true) p
  refine ⟨a ++ b,by rw [List.length_append,la,lb]; omega,?_⟩
  rintro (_|_) s ⟨v,h,m,d⟩
  · have self := (Equivalent.refl s).cost.mono (Nat.zero_le (fare F))
    exact ⟨s,List.mem_append_left _ (ha false s ⟨v,h,m,d,by simp⟩),v,h,self,self⟩
  obtain ⟨mem,out⟩ := fix (normal_outside v h d r)
  obtain ⟨t,n,l,vt,g,plus,dt,⟨j,eq⟩,f,k⟩ :=
    navigate (mobile r idx) r v h (canonical_sign _) d mem out
  obtain ⟨w,o,e,form,dw,keep⟩ := canonical_pinned vt g plus dt
  rw [word_size g dt] at form
  have vw := e.proper vt
  refine ⟨w,?_,vw,form,f.equiv (.refl _) e,k.equiv e (.refl _)⟩
  have fixed := (keep j).trans eq
  cases j
  · exact List.mem_append_left _ (ha true w ⟨vw,form,o,dw,fun _ =>
      ((normal_start form o F.root).1).trans fixed⟩)
  exact List.mem_append_right _ (hb w vw form o dw fixed)

end Qwe.Rauzy.Near
