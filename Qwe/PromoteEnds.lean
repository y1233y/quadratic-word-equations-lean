import Qwe.PromoteDefs

/-! The two normalized exterior letters for a cleared projection. -/
namespace Qwe.Rauzy.Promote
open Select Finite

theorem maximal {r : List Nat} {i j : Nat} (nd : (r ++ [j]).Nodup)
    (m : i ∈ r ++ [j]) (le : (r ++ [j]).idxOf j ≤ (r ++ [j]).idxOf i) : i = j := by
  rcases List.mem_append.mp m with mem | h
  · have no : j ∉ r := fun h => (List.nodup_append.mp nd).2.2 _ h _ List.mem_cons_self rfl
    rw [List.idxOf_append,ite_eq_right no,List.idxOf_cons_self,Nat.zero_add,
      List.idxOf_append,ite_eq_left mem] at le
    exact False.elim (Nat.not_le_of_lt (List.idxOf_lt_length_of_mem mem) le)
  · exact List.mem_singleton.mp h

theorem nonnegative_of_positive_name {p : Local.Row} {x : Int} (v : Valid (state p)) (h : x ∈ p)
    (n : ¬Neg (state p) x.natAbs) : 0 ≤ x := by
  have sign : signAt (state p).2 x.natAbs = decide (x < 0) :=
    signAt_mem (v.2.nodup v.1) (List.mem_map_of_mem h)
  have upper (l : List Nat) : signAt ((l.map Int.ofNat).map cell) x.natAbs = false := by
    induction l with
    | nil => rfl
    | cons i l ih =>
      rw [List.map_cons,List.map_cons,signAt_cons,ih]
      simp [cell,show ¬ (i : Int) < 0 by omega]
  change ¬ (signAt (state p).1 x.natAbs != signAt (state p).2 x.natAbs) = true at n
  rw [sign,show signAt (state p).1 x.natAbs = false from upper _] at n
  simpa using n

theorem ends_given {p : Local.Row} {n : Nat} {l : List Nat} (v : Proper (state p))
    (len : 2 ≤ p.length) (top : names (state p).1 = (1::l) ++ [n])
    (clear : Clear (state p)) (base : Base (state p)) :
    ∃ m : Local.Row, p = Int.ofNat n :: (m ++ [1]) ∧ (m.map Int.natAbs).Perm l := by
  obtain ⟨_,_,h⟩ := base
  obtain ⟨x,u,eq⟩ := List.exists_cons_of_ne_nil (show p ≠ [] by rintro rfl; simp at len)
  obtain ⟨m,y,eq'⟩ := (List.eq_nil_or_concat u).resolve_left (by rintro rfl; simp [eq] at len)
  rw [List.concat_eq_append] at eq'
  rw [eq'] at eq
  have bot : names (state p).2 = (x.natAbs::m.map Int.natAbs) ++ [y.natAbs] := by
    change names (p.map cell) = _
    rw [row_names,eq,List.map_cons,List.map_append]; rfl
  have xh : X (state p) = 1 := by rw [X,top]; rfl
  have yh : Y (state p) = x.natAbs := by rw [Y,bot]; rfl
  have ye : Y (state p) = n := by
    have r := clear.1 n (by rw [Mem,top]; simp)
    have m := y_mem v
    rw [Mem,top] at m
    rw [U,U,top] at r
    have nd := v.1.1
    rw [top] at nd
    exact maximal nd m r
  have xe : X (state p) = y.natAbs := by
    have r := clear.2 y.natAbs (v.1.2.mem_iff.mpr (by rw [bot]; simp))
    have m := v.1.2.mem_iff.mp (x_mem v)
    have nd := v.1.2.nodup v.1.1
    rw [bot] at m nd
    rw [V,V,bot] at r
    exact maximal nd m r
  have nx := nonnegative_of_positive_name v.1 (x := x) (by rw [eq]; simp) (by rw [←yh]; exact h.second)
  have ny := nonnegative_of_positive_name v.1 (x := y) (by rw [eq]; simp) (by rw [←xe]; exact h.first)
  have xx : x = Int.ofNat n := by
    rw [←ye,yh]
    exact (Int.natAbs_of_nonneg nx).symm
  have yy : y = 1 := by omega
  have perm := v.1.2.symm
  rw [top,bot,←yh,ye,←xe,xh] at perm
  have pp : (n::m.map Int.natAbs ++ [1]).Perm (n::1::l) :=
    perm.trans (List.perm_append_comm (l₁ := 1::l) (l₂ := [n]))
  exact ⟨m,by rw [eq,xx,yy],(List.perm_append_comm.trans pp.cons_inv).cons_inv⟩

theorem ends {p : Local.Row} (v : Proper (state p)) (len : p.length = 6)
    (clear : Clear (state p)) (base : Base (state p)) :
    ∃ m : Local.Row, p = 6 :: (m ++ [1]) ∧ (m.map Int.natAbs).Perm [2,3,4,5] :=
  ends_given (n := 6) v (by omega)
    (by simp only [state,pair,row_names,indices_top,len]; rfl) clear base

end Qwe.Rauzy.Promote
