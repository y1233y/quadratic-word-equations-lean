import Qwe.ReturnIntervals
import Qwe.OrderedLift

/-! The order part of the negative block lemma in the exact form
needed for the entry step. Only DbcA and DcAb are required here
because the two rows can be interchanged. -/
namespace Qwe.Rauzy.Return
open Select Marked
variable {s t root : State} {d : Bool} {i j a b : Nat} {le : a ≤ b}

/-- A projection that retains both heads cannot have one of the
rows of Appendix A.4. Both readings of the pair are allowed. -/
def Clean (s : State) :=
  ∀ (d : Bool) (u v : List Nat), u.Perm v → (∀ i ∈ u, Mem s i) →
    u.head? = some (head s d) → v.head? = some (head s (!d)) →
    u.Pairwise (fun i j => pos s d i < pos s d j) →
    v.Pairwise (fun i j => pos s (!d) i < pos s (!d) j) →
    Near.code s u v ∉ Local.required

theorem clean_after (enough : Near.radius + 3 ≤ a) (hi : 6 ≤ mu root)
    (ex : (geometry a b le).Exterior root s)
    (p : Proper t) (go : Cost (3*s.1.length) s t) (back : Cost (3*s.1.length) t s) : Clean t := by
  intro d u v perm sub hu hv up down
  cases d
  · exact Near.ordered_after le enough hi ex p go back perm (fun {_} m => sub _ m) hu hv up down
  · exact Near.ordered_after_swap le enough hi ex p go back perm
      (fun {_} m => p.1.2.mem_iff.mp (sub _ m)) hu hv up down

theorem outside_clean (enough : Near.radius + 3 ≤ a) (hi : 6 ≤ mu root)
    (ex : (geometry a b le).Exterior root s) : Clean s := by
  have id : Cost (3*s.1.length) s s := (Equivalent.refl _).cost.mono (Nat.zero_le _)
  exact clean_after enough hi ex ex.1.1 id id

theorem Standard.sign (std : Standard s) (d : Bool) :
    Negative.negative (forget s) (head s d) = false := ((std.live d).positive std.ok.1).2

theorem Standard.reverse (std : Standard s) (clear : Clean s) (mi : Mark s i) (mj : Mark s j)
    (left : Inner s d i) (right : Inner s d j) (lt : pos s d i < pos s d j)
    (hit : Inner s (!d) j) :
    Inner s (!d) i ∧ pos s (!d) j < pos s (!d) i := by
  have p := std.ok
  obtain ⟨lx,rx⟩ := std.inside mi left
  obtain ⟨ly,ry⟩ := std.inside mj right
  obtain ⟨lo,hi⟩ := std.inside mj hit
  rw [Bool.not_not] at hi
  have neq : i ≠ j := fun e => by rw [e] at lt; omega
  have ij := different p.1 (!d) mi.mem mj.mem neq
  have xy := mixed p d
  have xi := (mi.ne p (std.live d)).symm
  have xj := (mj.ne p (std.live d)).symm
  have iy := mi.ne p (std.live (!d))
  have jy := mj.ne p (std.live (!d))
  have sub : ∀ z ∈ [head s d,i,j,head s (!d)], Mem s z := by
    simp [head_mem p,mi.mem,mj.mem]
  have top : [head s d,i,j,head s (!d)].Pairwise (fun u v => pos s d u < pos s d v) := by
    simp [List.pairwise_cons]
    grind
  have ni := mi.neg
  have nj := mj.neg
  unfold Select.Neg at ni nj
  by_cases yes : Inner s (!d) i
  · obtain ⟨l,r⟩ := std.inside mi yes
    rw [Bool.not_not] at r
    refine ⟨yes,?_⟩
    apply Classical.byContradiction
    intro no
    have perm : [head s d,i,j,head s (!d)].Perm [head s (!d),i,j,head s d] := by
      exact (List.reverse_perm [head s d,i,j,head s (!d)]).symm.trans (.cons _ (.swap ..))
    have bot : [head s (!d),i,j,head s d].Pairwise (fun u v => pos s (!d) u < pos s (!d) v) := by
      simp [List.pairwise_cons]
      grind
    have fail := clear d _ _ perm sub rfl rfl top bot
    simp [Near.code,List.idxOf_cons,ni,nj,std.sign,xy,xi,xj,iy,jy,neq] at fail
    exact fail (by decide +kernel)
  · have out := std.outside mi yes
    rw [Bool.not_not] at out
    have perm : [head s d,i,j,head s (!d)].Perm [head s (!d),j,head s d,i] := by
      exact (List.reverse_perm [head s d,i,j,head s (!d)]).symm.trans (.cons _ (.cons _ (.swap ..)))
    have bot : [head s (!d),j,head s d,i].Pairwise (fun u v => pos s (!d) u < pos s (!d) v) := by
      simp [List.pairwise_cons]
      grind
    have fail := clear d _ _ perm sub rfl rfl top bot
    simp [Near.code,List.idxOf_cons,ni,nj,std.sign,xy,xi,xj,iy,jy,neq] at fail
    exact False.elim (fail (by decide +kernel))

theorem no_bad_order (enough : Near.radius + 3 ≤ a) (hi : 6 ≤ mu root)
    (ex : (geometry a b le).Exterior root s) (opp : Active s (head s (!d))) :
    ¬ BadOrder s d := by
  rintro ⟨i,j,mi,mj,ni,nj,first,lt,hit,wrong⟩
  have p := ex.1.1
  have ii : Mark s i := ⟨mi,ni⟩
  have jj : Mark s j := ⟨mj,nj⟩
  obtain ⟨k,hk,after⟩ := hit
  have two : k ≠ head s (!d) := by
    intro e
    rw [e,head_zero] at after
    omega
  obtain ⟨t,h⟩ := normalize p opp ⟨_,hk,two⟩
  have clean := clean_after enough hi ex h.result.ok h.go h.back
  have gap : Interval s d i j :=
    ⟨lt,fun _ act => iff_of_true (Nat.lt_trans lt (first _ act)) (first _ act)⟩
  have both := h.result.reverse clean (h.mark p ii) (h.mark p jj)
    ((h.inner p d).mp ⟨_,hk,Nat.lt_trans lt (first _ hk)⟩)
    ((h.inner p d).mp ⟨_,hk,first _ hk⟩) (h.interval p gap).1
    ((h.inner p (!d)).mp ⟨_,hk,after⟩)
  rcases wrong with out|near
  · exact out ((h.inner p (!d)).mpr both.1)
  · have bot : Interval s (!d) i j := by
      refine ⟨by omega,fun r hr => ?_⟩
      have neq := jj.diff p hr (!d)
      omega
    exact Nat.lt_asymm (h.interval p bot).1 both.2

end Qwe.Rauzy.Return
