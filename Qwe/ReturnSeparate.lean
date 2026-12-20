import Qwe.ReturnOutside

/-! If two inside negatives are separated by an active variable in
one row of standard form, they must be separated by it in the other
as well. What remains is precisely the five-name pattern EdCbA. -/
namespace Qwe.Rauzy.Return
open Select
variable {s : State} {d : Bool} {i j z : Nat}

def Separated (s : State) :=
  ∃ (d : Bool) (i j z : Nat), Mark s i ∧ Mark s j ∧ Active s z ∧
    pos s d (head s d) < pos s d i ∧ pos s d i < pos s d z ∧
    pos s d z < pos s d j ∧ pos s d j < pos s d (head s (!d)) ∧
    pos s (!d) (head s (!d)) < pos s (!d) j ∧ pos s (!d) j < pos s (!d) z ∧
    pos s (!d) z < pos s (!d) i ∧ pos s (!d) i < pos s (!d) (head s d)

theorem separate (std : Standard s) (clean : Clean s)
    (mi : Mark s i) (mj : Mark s j) (inside : ∀ d, Inner s d i) (in' : ∀ d, Inner s d j)
    (act : Active s z) (iz : pos s d i < pos s d z) (zj : pos s d z < pos s d j) :
    Separated s := by
  have p := std.ok
  obtain ⟨ix,iy⟩ := std.inside mi (inside d)
  obtain ⟨jx,jy⟩ := std.inside mj (in' d)
  obtain ⟨iy',ix'⟩ := std.inside mi (inside (!d))
  obtain ⟨jy',jx'⟩ := std.inside mj (in' (!d))
  rw [Bool.not_not] at ix' jx'
  have ji := (std.reverse clean mi mj (inside d) (in' d) (by omega) (in' _)).2
  obtain ⟨mz,nz⟩ := act.positive p.1
  change Mem s z at mz
  have xy := mixed p d
  have xi := (mi.ne p (std.live d)).symm
  have xj := (mj.ne p (std.live d)).symm
  have iY := mi.ne p (std.live (!d))
  have jY := mj.ne p (std.live (!d))
  have xz : head s d ≠ z := fun e => by rw [←e] at iz; omega
  have zy : z ≠ head s (!d) := fun e => by rw [e] at zj; omega
  have ij : i ≠ j := fun e => by rw [e] at iz; omega
  have xz' := different p.1 (!d) (head_mem p d) mz xz
  have zy' := different p.1 (!d) mz (head_mem p (!d)) zy
  have front := head_zero s (!d)
  have last := std.last (!d) z act
  rw [Bool.not_not] at last
  have ni := mi.neg
  have nj := mj.neg
  unfold Select.Neg at ni nj
  have top : [head s d,i,z,j,head s (!d)].Pairwise
      (fun u v => pos s d u < pos s d v) := by simp [List.pairwise_cons]; omega
  have sub : ∀ q ∈ [head s d,i,z,j,head s (!d)], Mem s q := by
    simp [head_mem p,mi.mem,mj.mem,mz]
  have niZ := mi.ne p act
  have nZj := (mj.ne p act).symm
  have ne := mi.diff p act (!d)
  have ne' := mj.diff p act (!d)
  by_cases small : pos s (!d) z < pos s (!d) j
  · have fail := ordered_fail clean d _ [head s (!d),z,j,i,head s d]
      sub (by simp; grind) rfl rfl top (by simp [List.pairwise_cons]; omega)
    simp [Near.code,List.idxOf_cons,ni,nj,nz,std.sign,xy,xi,xj,iY,jY,xz,zy,ij,niZ,nZj] at fail
    exact False.elim (fail (by decide +kernel))
  by_cases large : pos s (!d) i < pos s (!d) z
  · have fail := ordered_fail clean d _ [head s (!d),j,i,z,head s d]
      sub (by simp; grind) rfl rfl top (by simp [List.pairwise_cons]; omega)
    simp [Near.code,List.idxOf_cons,ni,nj,nz,std.sign,xy,xi,xj,iY,jY,xz,zy,ij,niZ,nZj] at fail
    exact False.elim (fail (by decide +kernel))
  exact ⟨d,i,j,z,mi,mj,act,ix,iz,zj,jy,jy',by omega,by omega,ix'⟩

theorem separated_of_guard (std : Standard s) (clean : Clean s)
    (mi : Mark s i) (mj : Mark s j) (inside : ∀ d, Inner s d i) (in' : ∀ d, Inner s d j)
    (lt : pos s d i < pos s d j) (no : ¬ Interval s d i j) : Separated s := by
  apply Classical.byContradiction
  intro bad
  apply no
  refine ⟨lt,fun z act => ⟨?_,Nat.lt_trans lt⟩⟩
  intro iz
  have ne := mj.diff std.ok act d
  have nlt : ¬pos s d z < pos s d j := fun h => bad (separate std clean mi mj inside in' act iz h)
  omega

theorem separate_pair (std : Standard s) (clean : Clean s)
    (mi : Mark s i) (mj : Mark s j) (inside : ∀ d, Inner s d i) (in' : ∀ d, Inner s d j)
    (diff : i ≠ j) (no : ∀ d, ¬ Interval s d i j) : Separated s := by
  have ne := different std.ok.1 false mi.mem mj.mem diff
  by_cases lt : pos s false i < pos s false j
  · exact separated_of_guard std clean mi mj inside in' lt (no false)
  have rev := (std.reverse clean mj mi (in' false) (inside false) (by omega) (inside _)).2
  exact separated_of_guard std clean mi mj inside in' rev (no true)

end Qwe.Rauzy.Return
