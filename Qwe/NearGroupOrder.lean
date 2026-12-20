import Qwe.NearPartition

/-! In either row the rank 0 belongs to the head, and rank 7 to the
opposite head. The other six ranks give the consecutive sections. -/
namespace Qwe.Rauzy.Near.Sections
open Select Promote
variable {s : State} {i j k l x y : Nat}

structure Layout (s : State) (i j : Nat) : Prop where
  ok : Proper s
  cl : Clear s
  sh : Shape s i j
  ord : Clique s i j

def upRank (s : State) (i j x : Nat) :=
  if x = X s then 0 else if x = Y s then 7 else band s i j x + 1

def dnRank (s : State) (i j x : Nat) :=
  if x = Y s then 0 else if x = X s then 7 else lower (band s i j x) + 1

def up (s : State) (i j k : Nat) := block (upRank s i j) (names s.1) (k+1)
def dn (s : State) (i j k : Nat) := block (dnRank s i j) (names s.2) (lower k + 1)

namespace Layout

theorem rel (a : Layout s i j) (m : Slot s i j k x) (n : Slot s i j l y) :
    RegularPair s k l x y := by
  have h := a.ord.1 i j a.sh x y m.1 n.1
  rwa [m.2,n.2] at h

theorem small (a : Layout s i j) (mx : Other s x) :
    band s i j x ≤ 5 ∧ lower (band s i j x) ≤ 5 := by
  have h := a.ord.2.1 x mx
  exact ⟨h,by unfold lower; split; decide; split <;> omega⟩

theorem size (a : Layout s i j) (mx : Mem s x) :
    upRank s i j x ≤ 7 ∧ dnRank s i j x ≤ 7 := by
  by_cases ex : x = X s
  · simp [upRank,dnRank,ex,xy a.ok]
  by_cases ey : x = Y s
  · simp [upRank,dnRank,ey,Ne.symm (xy a.ok)]
  have := a.small ⟨mx,ex,ey⟩
  simp only [upRank,dnRank,ite_eq_right ex,ite_eq_right ey]
  omega

theorem up_last (a : Layout s i j) (mx : Mem s x) (h : upRank s i j x = 7) : x = Y s := by
  by_cases ex : x = X s
  · simp [upRank,ex] at h
  apply Classical.byContradiction
  intro ey
  have := a.small ⟨mx,ex,ey⟩
  simp only [upRank,ite_eq_right ex,ite_eq_right ey] at h
  omega

theorem dn_last (a : Layout s i j) (mx : Mem s x) (h : dnRank s i j x = 7) : x = X s := by
  by_cases ey : x = Y s
  · simp [dnRank,ey] at h
  apply Classical.byContradiction
  intro ex
  have := a.small ⟨mx,ex,ey⟩
  simp only [dnRank,ite_eq_right ex,ite_eq_right ey] at h
  omega

theorem up_sort (a : Layout s i j) :
    (names s.1).Pairwise (fun x y => upRank s i j x ≤ upRank s i j y) := by
  apply monotone a.ok.1.1
  intro x mx y my lt
  change U s x < U s y at lt
  have ex : x ≠ Y s := fun h => Nat.not_le_of_lt lt (h.symm ▸ a.cl.1 y my)
  have ey : y ≠ X s := by intro h; rw [h,u_zero a.ok] at lt; omega
  by_cases xh : x = X s
  · simp [upRank,xh]
  by_cases yh : y = Y s
  · have e : upRank s i j y = 7 := by simp [upRank,yh,Ne.symm (xy a.ok)]
    rw [e]; exact (a.size mx).1
  simp only [upRank,ite_eq_right ex,ite_eq_right ey,ite_eq_right xh,ite_eq_right yh]
  exact Nat.succ_le_succ ((a.ord.1 i j a.sh x y ⟨mx,xh,ex⟩ ⟨my,ey,yh⟩).2.1 lt)

theorem dn_sort (a : Layout s i j) :
    (names s.2).Pairwise (fun x y => dnRank s i j x ≤ dnRank s i j y) := by
  apply monotone (a.ok.1.2.nodup a.ok.1.1)
  intro x bx y by' lt
  have mx := a.ok.1.2.mem_iff.mpr bx
  have my := a.ok.1.2.mem_iff.mpr by'
  change V s x < V s y at lt
  have ex : x ≠ X s := fun h => Nat.not_le_of_lt lt (h.symm ▸ a.cl.2 y my)
  have ey : y ≠ Y s := by intro h; rw [h,v_zero a.ok] at lt; omega
  by_cases xh : x = Y s
  · simp [dnRank,xh]
  by_cases yh : y = X s
  · have e : dnRank s i j y = 7 := by simp [dnRank,yh,xy a.ok]
    rw [e]; exact (a.size mx).2
  simp only [dnRank,ite_eq_right ex,ite_eq_right ey,ite_eq_right xh,ite_eq_right yh]
  exact Nat.succ_le_succ ((a.ord.1 i j a.sh x y ⟨mx,ex,xh⟩ ⟨my,yh,ey⟩).2.2.1 lt)

theorem top (a : Layout s i j) :
    names s.1 = X s :: (up s i j 0 ++ up s i j 1 ++ up s i j 2 ++ up s i j 3 ++
      up s i j 4 ++ up s i j 5 ++ [Y s]) := by
  have h := partition8 a.up_sort fun _ m => (a.size m).1
  have first := one (r := upRank s i j) (n := 0) a.ok.1.1 (x_mem a.ok)
    (by simp [upRank]) (by intro y _ e; unfold upRank at e; split at e; assumption; split at e <;> omega)
  have last := one (r := upRank s i j) (n := 7) a.ok.1.1 (y_mem a.ok)
    (by simp [upRank,Ne.symm (xy a.ok)]) (fun _ m => a.up_last m)
  rw [first,last] at h
  simp only [List.cons_append,List.nil_append] at h
  exact h

theorem bottom (a : Layout s i j) :
    names s.2 = Y s :: (dn s i j 0 ++ dn s i j 5 ++ dn s i j 2 ++ dn s i j 3 ++
      dn s i j 4 ++ dn s i j 1 ++ [X s]) := by
  have nd := a.ok.1.2.nodup a.ok.1.1
  have h := partition8 a.dn_sort fun _ m => (a.size (a.ok.1.2.mem_iff.mpr m)).2
  have first := one (r := dnRank s i j) (n := 0) nd (a.ok.1.2.mem_iff.mp (y_mem a.ok))
    (by simp [dnRank]) (by intro y _ e; unfold dnRank at e; split at e; assumption; split at e <;> omega)
  have last := one (r := dnRank s i j) (n := 7) nd (a.ok.1.2.mem_iff.mp (x_mem a.ok))
    (by simp [dnRank,xy a.ok]) (fun _ m => a.dn_last (a.ok.1.2.mem_iff.mpr m))
  rw [first,last] at h
  simp only [List.cons_append,List.nil_append] at h
  exact h

end Layout
end Qwe.Rauzy.Near.Sections
