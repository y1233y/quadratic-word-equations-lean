import Qwe.ReturnOrder
import Qwe.SelectGraphCore

/-! An outside negative cannot have an inversion edge leading out of
the outside class. Use the order lemma first, reducing the six listed
boundary tests to just two, up to row interchange. -/
namespace Qwe.Rauzy.Return
open Select
variable {s : State} {d : Bool} {i j z : Nat}

def Out (s : State) (j : Nat) := Mark s j ∧ ∀ d, ¬ Inner s d j

theorem ordered_fail (clean : Clean s) (d : Bool) (u v : List Nat)
    (sub : ∀ i ∈ u, Mem s i) (same : ∀ i, i ∈ u ↔ i ∈ v)
    (hu : u.head? = some (head s d)) (hv : v.head? = some (head s (!d)))
    (top : u.Pairwise (fun i j => pos s d i < pos s d j))
    (bot : v.Pairwise (fun i j => pos s (!d) i < pos s (!d) j)) :
    Near.code s u v ∉ Local.required := by
  have nd : u.Nodup := top.imp (fun {i j} lt eq => by subst j; omega)
  have nd' : v.Nodup := bot.imp (fun {i j} lt eq => by subst j; omega)
  exact clean d u v ((List.perm_ext_iff_of_nodup nd nd').mpr same) sub hu hv top bot

theorem full_inner (std : Standard s) (mi : Mem s i) (p : Positive s i)
    (h : Inner s d i) : Active s i := by
  obtain ⟨j,act,lt⟩ := h
  exact before_active std.ok.1 mi p act lt

private theorem boundary (std : Standard s) (clean : Clean s)
    (mi : Mark s i) (ins : ∀ d, Inner s d i)
    (out : Out s j) (mz : Mem s z) (no : ¬ Out s z)
    (lt : pos s d z < pos s d j) (gt : pos s (!d) j < pos s (!d) z) : False := by
  have p := std.ok
  have mj := out.1
  obtain ⟨ix,iy⟩ := std.inside mi (ins d)
  obtain ⟨iy',ix'⟩ := std.inside mi (ins (!d))
  rw [Bool.not_not] at ix'
  have jy := std.outside mj (out.2 d)
  have jx' := std.outside mj (out.2 (!d))
  rw [Bool.not_not] at jx'
  have late : ∀ w, Active s w → pos s (!d) w < pos s (!d) z := by
    intro w hw
    have le := std.last (!d) w hw
    rw [Bool.not_not] at le
    omega
  have inactive : ¬Active s z := fun a => Nat.lt_irrefl _ (late z a)
  have no' : ¬Inner s (!d) z := by
    rintro ⟨w,a,h⟩
    exact Nat.lt_asymm h (late w a)
  have xy := mixed p d
  have xi := (mi.ne p (std.live d)).symm
  have xj := (mj.ne p (std.live d)).symm
  have iY := mi.ne p (std.live (!d))
  have jY := mj.ne p (std.live (!d))
  have xz : head s d ≠ z := fun e => inactive (e ▸ std.live d)
  have yz : head s (!d) ≠ z := fun e => inactive (e ▸ std.live (!d))
  have ij : i ≠ j := fun e => by rw [e] at iy; omega
  have iz : i ≠ z := fun e => no' (e ▸ ins _)
  have zj : z ≠ j := fun e => by rw [e] at lt; omega
  have ni := mi.neg
  have nj := mj.neg
  unfold Select.Neg at ni nj
  have bot : [head s (!d), i, head s d, j, z].Pairwise
      (fun i j => pos s (!d) i < pos s (!d) j) := by simp [List.pairwise_cons]; omega
  cases nz : Negative.negative (forget s) z with
  | true =>
    have zmark : Mark s z := ⟨mz,nz⟩
    have inside : Inner s d z := by
      apply Classical.byContradiction
      intro bad
      apply no
      refine ⟨zmark,fun b => ?_⟩
      rcases nondist d b with rfl|rfl
      · exact bad
      · exact no'
    have order : pos s d i < pos s d z := by
      have ne := different p.1 d mi.mem mz iz
      have notBelow : ¬ pos s d z < pos s d i :=
        fun v => no' (std.reverse clean zmark mi inside (ins _) v (ins _)).1
      omega
    have zy := (std.inside zmark inside).2
    have fail := ordered_fail clean d [head s d,i,z,head s (!d),j] _
      (by simp [mi.mem,mj.mem,mz,head_mem p]) (by simp; grind) rfl rfl
      (by simp [List.pairwise_cons]; omega) bot
    simp [Near.code,List.idxOf_cons,ni,nj,nz,std.sign,xy,xi,xj,iY,xz,ij,iz,zj,
      Ne.symm yz,Ne.symm jY] at fail
    exact fail (by decide +kernel)
  | false =>
    have zy : pos s d (head s (!d)) < pos s d z := by
      have ne := different p.1 d (head_mem p (!d)) mz yz
      have notBelow : ¬ pos s d z < pos s d (head s (!d)) :=
        fun v => inactive (full_inner std mz nz ⟨_,std.live (!d),v⟩)
      omega
    have fail := ordered_fail clean d [head s d,i,head s (!d),z,j] _
      (by simp [mi.mem,mj.mem,mz,head_mem p]) (by simp; grind) rfl rfl
      (by simp [List.pairwise_cons]; omega) bot
    simp [Near.code,List.idxOf_cons,ni,nj,nz,std.sign,xy,xi,xj,iY,xz,yz,ij,iz,zj,jY.symm] at fail
    exact fail (by decide +kernel)

theorem no_outside (std : Standard s) (clean : Clean s)
    (mi : Mark s i) (ins : ∀ d, Inner s d i) (mj : Mem s j) : ¬ Out s j := by
  have p := std.ok
  apply connected p (fun z => ¬Out s z) _ _ j mj
  · intro out
    exact out.1.ne p (std.live false) rfl
  · intro u v mu _ edge good out
    have ne : u ≠ v := fun e => good (e.symm ▸ out)
    have diff' := different p.1 false mu out.1.mem ne
    have diff := different p.1 true mu out.1.mem ne
    change ¬(pos s false u < pos s false v ↔ pos s true u < pos s true v) at edge
    by_cases h : pos s false u < pos s false v
    · exact boundary (d := false) std clean mi ins out mu good h
        (show pos s true v < pos s true u by omega)
    · exact boundary (d := true) std clean mi ins out mu good (by omega)
        (show pos s false v < pos s false u by omega)

end Qwe.Rauzy.Return
