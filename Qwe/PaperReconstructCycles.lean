import Qwe.PaperReconstructUnique

/-! A complete alternating cycle in each row is necessary and
sufficient. Both directions keep the two auxiliary matchings as
functions on the actual points. -/
namespace Qwe.Rauzy.Diagram.Reconstruct
open Trace

private theorem carry {E D D' : List Pair} {x y : Point} {P l : List Point}
    (p : Alternates E D x l y) (left : Perfect P D) (right : Perfect P D')
    (same : partner D = partner D') : Alternates E D' x l y := by
  induction p with
  | done => exact .done
  | @step a b c _ _ e k _ ih =>
    have hit : b ∈ P := left.support.mem_iff.mp (List.mem_map_of_mem (f := Prod.fst) k)
    obtain ⟨⟨b',c'⟩,k',h⟩ := List.mem_map.mp (right.support.mem_iff.mpr hit)
    change b' = b at h
    subst b'
    have eq : c' = c := (right.get k').symm.trans ((congrFun same.symm b).trans (left.get k))
    exact .step e (eq ▸ k') ih

theorem cycles_iff {F : Frame} {a h b : Point} {M : List Pair}
    (r : Regular F) (cover : ((close F.root a h b M).map Prod.fst).Perm F.points) :
    (symmetric F.top ∧ symmetric F.bottom ∧
      single F.points F.top (close F.root a h b M) a ∧
      single F.points F.bottom (close F.root b h a M) b) ↔
    ∃ s m, Trace.Good F m s ∧ origin F m s = h ∧ tip F m s false = a ∧
      tip F m s true = b ∧ R₀ F m s = partner (close F.root a h b M) ∧
      L F m s = partner (close F.root b h a M) ∧ s.1.length = M.length+2 := by
  constructor
  · rintro ⟨top,bot,up,dn⟩
    obtain ⟨s,m,v,d,e,o,x,y,_,_,p,q,len⟩ := recover r top bot cover up dn
    exact ⟨s,m,⟨r,e,v,d⟩,o,x,y,p,q,len⟩
  · rintro ⟨s,m,v,_,x,y,p,q,_⟩
    obtain ⟨ls,_,us,walk⟩ := v.dis.cycle r false (nonempty v.d false)
    obtain ⟨lt,_,vt,read⟩ := v.dis.cycle r true (nonempty v.d true)
    have upper := carry walk (v.aux false) (top_perfect r.top cover) p
    have lower := carry read (v.aux true) (bottom_perfect r.top cover) q
    unfold tip at x y
    rw [x] at upper
    rw [y] at lower
    exact ⟨fun e => v.dis.reverse (b := false) e,
      fun e => v.dis.reverse (b := true) e,⟨_,us,upper⟩,⟨_,vt,lower⟩⟩

end Qwe.Rauzy.Diagram.Reconstruct
