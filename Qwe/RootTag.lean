import Qwe.RootCount

/-! Replacing gap labels leaves positions and the two involutions
unchanged, so it does not affect the number of contracted variables. -/
namespace Qwe.Rauzy.Marked
open Diagram

variable {F : Frame} {m : Place} {s : State}

private theorem start_tag (m : Place) (z : Point) (b : Bool) (u : Row) :
    initial m z (u.map (labelCell b)) = initial m z u := by
  cases u <;> rfl

private theorem ends_tag (m : Place) (z : Point) (b : Bool) (u : Row) :
    endpoints (gaps m z (u.map (labelCell b))) = endpoints (gaps m z u) := by
  induction u with
  | nil => rfl
  | cons x u ih =>
    rw [List.map_cons,gaps,gaps,start_tag]
    unfold endpoints at *
    rw [List.map_append,List.map_append,ih]
    rfl

private theorem support_perm {u w : List Arc} (p : (endpoints u).Perm (endpoints w)) :
    (u.map Prod.fst).Perm (w.map Prod.fst) := by
  simpa [endpoints,Function.comp_def] using p.map Prod.fst

private theorem match_perm {u w : List Pair} {xs ys : List Point}
    (a : Perfect xs u) (b : Perfect ys w) (p : u.Perm w) {x : Point} (hx : x ∈ xs) :
    partner u x = partner w x := by
  obtain ⟨⟨y,z⟩,h,rfl⟩ := List.mem_map.mp (a.support.mem_iff.mpr hx)
  exact (a.get h).trans (b.get (p.mem_iff.mp h)).symm

theorem tag_frame (d : Displays F m s) (r : Regular F) :
    ∃ G, Displays G m (tagged s) ∧ Regular G ∧
      nonparallel G m (tagged s).1 = nonparallel F m s.1 := by
  let G : Frame := ⟨F.root,gaps m F.root (tagged s).1,gaps m F.root (tagged s).2⟩
  have e : Displays G m (tagged s) := by
    refine ⟨?_,.rfl,.rfl⟩
    exact (start_tag _ _ false _).trans (d.meet.trans (start_tag _ _ true _).symm)
  have ep (j : Bool) : (endpoints (G.row j)).Perm (endpoints (F.row j)) := by
    have h : G.row j = gaps m F.root ((side s j).map (labelCell j)) := by cases j <;> rfl
    rw [h,ends_tag]
    exact (d.row j).map _
  have top : (G.top.map Prod.fst).Perm (F.top.map Prod.fst) := support_perm (ep false)
  have bot : (G.bottom.map Prod.fst).Perm (F.bottom.map Prod.fst) := support_perm (ep true)
  have reg : Regular G := ⟨top.symm.nodup r.top,bot.symm.nodup r.bottom,
    (top.trans r.shared).trans bot.symm⟩
  refine ⟨G,e,reg,?_⟩
  have eq : G.points.countP (freePoint G) = F.points.countP (freePoint F) := by
    apply top.countP_congr
    intro x hx
    have same (j : Bool) := match_perm (e.gap_perfect reg j) (d.gap_perfect r j) (ep j) hx
    have t : T G x = T F x := same false
    have b : B G x = B F x := same true
    rw [freePoint,freePoint,t,b]
  rw [Count.double e reg false,Count.double d r false] at eq
  exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) eq

end Qwe.Rauzy.Marked
