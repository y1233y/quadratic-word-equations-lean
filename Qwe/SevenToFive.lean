import Qwe.SevenJoin
import Qwe.FiveChoice

/-! Each seven-name representative has a full five-name submatrix.
Its extra name is adjacent to both heads, so remains active after
restoring all deleted pairs. -/
namespace Qwe.Rauzy.Seven
open Finite Select Promote Inversion

private theorem internal_of_check {s : State} {e : Nat} (shape : Check.shape s 5 6 = true)
    (inn : Check.internal s e = true) (ne : e ≠ 5) (ne' : e ≠ 6)
    (full : Check.nonsingular (mat s) [X s,Y s,5,6,e] = true) : Internal s := by
  simp only [Check.internal,decide_eq_true_eq] at inn
  exact ⟨5,6,e,Check.shape_ok shape,inn.2,ne,ne',Check.nonsingular_ok full⟩

set_option maxHeartbeats 1000000 in
theorem rep_internal (i : Bool) : Internal (state (rep i)) := by
  cases i
  · apply internal_of_check (e := 4) <;> decide +kernel
  · apply internal_of_check (e := 3) <;> decide +kernel

variable {s : State}

/-- Keep the ordinary signed paths in both directions and their precise
endpoints. A single length bound on seven names suffices for each lift. -/
theorem to_rep (v : Proper s) (o : Opened s) :
    ∃ t as bs i f, Path s as t ∧ Path t bs s ∧ Proper t ∧
      Proper (state (rep i)) ∧ Emb (state (rep i)) t f ∧
      runs as ≤ SmallSize.bound 7 ∧ runs bs ≤ SmallSize.bound 7 := by
  obtain ⟨w,d,q,_,_,_,rfl⟩ := o
  obtain ⟨i,u,_,_,go,back,vu,h⟩ := paper_reduce q
  have e : Bare u (state (rep i)) := Equivalent.symm h
  have vi : Proper (state (rep i)) :=
    ⟨e.valid vu.1,e.distinct vu.2.1,e.irred vu.2.2⟩
  obtain ⟨f,num⟩ := Numbering.of_bare vi.1 h
  obtain ⟨_,p,len⟩ := SmallSize.shorten q.1.1 go
  obtain ⟨_,r,len'⟩ := SmallSize.shorten vu.1 back
  rw [q.2.1] at len
  rw [back.length,q.2.1] at len'
  obtain ⟨as,out,up,_⟩ := p.lift d v.1
  have big := out.valid v.1
  obtain ⟨bs,ret,down,_⟩ := r.lift d big
  have done : Proper (expandState d u) := ⟨big,out.distinct v.2.1,ret.irred big v.2.2⟩
  refine ⟨_,_,_,i,_,out,ret,done,vi,(Emb.numbered num vi).trans (Emb.expand vu big),?_,?_⟩
  · rw [up]
    exact Nat.le_trans (runs_le_length _) len
  · rw [down]
    exact Nat.le_trans (runs_le_length _) len'

theorem to_internal (v : Proper s) (o : Opened s) :
    ∃ t as bs, Path s as t ∧ Path t bs s ∧ Proper t ∧ Internal t ∧
      runs as ≤ SmallSize.bound 7 ∧ runs bs ≤ SmallSize.bound 7 := by
  obtain ⟨t,as,bs,i,_,go,back,vt,vi,emb,u,w⟩ := to_rep v o
  exact ⟨t,as,bs,go,back,vt,emb.internal vi (rep_internal i),u,w⟩

theorem to_five (v : Proper s) (o : Opened s) :
    ∃ t as bs, Path s as t ∧ Path t bs s ∧ Proper t ∧ ActiveFive t ∧
      runs as ≤ SmallSize.bound 7 ∧ runs bs ≤ SmallSize.bound 7 := by
  obtain ⟨t,as,bs,go,back,vt,h,u,w⟩ := to_internal v o
  exact ⟨t,as,bs,go,back,vt,h.active,u,w⟩

end Qwe.Rauzy.Seven
