import Qwe.PromoteShape

/-! The two head names of a clear projection onto P are the two last
names, with the same signs. This fact is used both for the chord
matrix in §8 and for rotations in §14. -/
namespace Qwe.Rauzy.Near
open Select Promote
variable {s : State} {u v : Row} {x y : Cell}

structure Cleared (s : State) : Prop where
  ok : Proper s
  cl : Clear s
  base : Base s

theorem last_idx (nd : (names (u ++ x::v)).Nodup) :
    (names (u ++ x::v)).idxOf x.name = u.length := by
  have no : x.name ∉ names u := fun m =>
    (List.nodup_append.mp (show (names u ++ names (x::v)).Nodup by
      simpa [names] using nd)).2.2 _ m _ List.mem_cons_self rfl
  simp [names,List.idxOf_append,show x.name ∉ u.map Cell.name from no]

theorem Cleared.last (c : Cleared s) (h : s.1 = u ++ [x]) : Y s = x.name := by
  have mem : Mem s x.name := by simp [Mem,h,names]
  have l := c.cl.1 _ mem
  have le := List.idxOf_lt_length_of_mem (y_mem c.ok)
  have e : U s x.name = u.length := by
    rw [U,h]; exact last_idx (by rw [←h]; exact c.ok.1.1)
  change U s (Y s) < (names s.1).length at le
  rw [names,h,List.length_map,List.length_append,List.length_singleton] at le
  exact Classical.byContradiction fun ne => by
    have := u_ne (y_mem c.ok) mem ne
    omega

theorem Cleared.last' (c : Cleared s) (h : s.2 = u ++ [x]) : X s = x.name := by
  have mem : Mem s x.name := c.ok.1.2.mem_iff.mpr (by simp [h,names])
  have l := c.cl.2 _ mem
  have le := List.idxOf_lt_length_of_mem (c.ok.1.2.mem_iff.mp (x_mem c.ok))
  have e : V s x.name = u.length := by
    rw [V,h]; exact last_idx (by rw [←h]; exact c.ok.1.2.nodup c.ok.1.1)
  change V s (X s) < (names s.2).length at le
  rw [names,h,List.length_map,List.length_append,List.length_singleton] at le
  exact Classical.byContradiction fun ne => by
    have := v_ne c.ok (x_mem c.ok) mem ne
    omega

theorem Cleared.sign (c : Cleared s) (a : x ∈ s.1) (b : y ∈ s.2) (e : x.name = y.name)
    (good : ¬Select.Neg s x.name) : x.sign = y.sign := by
  change ¬ (signAt s.1 x.name != signAt s.2 x.name) = true at good
  rw [signAt_mem c.ok.1.1 a,e,signAt_mem (c.ok.1.2.nodup c.ok.1.1) b] at good
  simpa using good


theorem Cleared.size (c : Cleared s) : 4 ≤ s.1.length := by
  obtain ⟨i,j,p⟩ := c.base
  have ne : i ≠ j := fun e => by subst j; exact Nat.lt_irrefl _ p.up
  have nd : [i,j,X s,Y s].Nodup := by
    simp [ne,xy c.ok,p.one.1.2.1,p.one.1.2.2,p.two.1.2.1,p.two.1.2.2]
  have b : [i,j,X s,Y s] ⊆ names s.1 := by
    simp [List.cons_subset]
    exact ⟨p.one.1.1,p.two.1.1,x_mem c.ok,y_mem c.ok⟩
  simpa [names] using nd.length_le_of_subset b

theorem Cleared.aligned (c : Cleared s) :
    ∃ x y l r g h, s = (x :: (l ++ [⟨y.name,y.sign,g⟩]),
      y :: (r ++ [⟨x.name,x.sign,h⟩])) := by
  obtain ⟨i,j,p⟩ := c.base
  obtain ⟨_,_,t,b,_⟩ := heads c.ok
  obtain ⟨x,l,a,ex,_⟩ := List.map_eq_cons_iff.mp t
  obtain ⟨y,r,d,ey,_⟩ := List.map_eq_cons_iff.mp b
  have large := c.size
  have len : s.1.length = s.2.length := by simpa [names] using c.ok.1.2.length_eq
  change s.1 = _ at a
  change s.2 = _ at d
  have na : l ≠ [] := by intro e; rw [a,e] at large; contradiction
  have nb : r ≠ [] := by intro e; rw [d,e] at len; simp at len; omega
  obtain ⟨u,w,h⟩ : ∃ u w, l = u ++ [w] := ⟨_,_,(List.dropLast_concat_getLast na).symm⟩
  obtain ⟨v,z,k⟩ : ∃ v z, r = v ++ [z] := ⟨_,_,(List.dropLast_concat_getLast nb).symm⟩
  rw [h] at a
  rw [k] at d
  have tw := c.last (u := x::u) (x := w) a
  have bz := c.last' (u := y::v) (x := z) d
  have en := ex.trans bz
  have fn := ey.trans tw
  have es := c.sign (x := x) (y := z) (by simp [a]) (by simp [d]) en
    (by rw [show x.name = X s from ex]; exact p.first)
  have fs := c.sign (x := w) (y := y) (by simp [a]) (by simp [d]) fn.symm
    (by rw [←tw]; exact p.second)
  exact ⟨x,y,u,v,w.gap,z.gap,Prod.ext (by rw [a,fn,←fs]) (by rw [d,en,es])⟩

end Qwe.Rauzy.Near
