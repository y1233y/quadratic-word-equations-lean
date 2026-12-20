import Qwe.PaperLiteral
import Qwe.SevenRoutes
import Qwe.PaperSevenFixedData

/-! §9.1. Follow the exchanges to a representative, then replay the
reverse exchanges. On a single rooted cycle the second path already
returns every directed gap, up to a signed renaming. -/
namespace Qwe.Rauzy.Seven
open Select Finite Promote Diagram

variable {s : State}

/-- Realize the certified paths on the input diagram. -/
theorem paper_core (v : Proper s) (n : s.1.length = 7) (cy : Marked.cycles s = 1)
    (c : Clear s) (b : Base s) :
    ∃ i t as j, Path s as t ∧ Cost j t s ∧ Proper t ∧ Bare (state (rep i)) t := by
  obtain ⟨p,e⟩ := represent v.1
  obtain ⟨_,num⟩ := Numbering.of_bare v.1 e
  have len : p.length = 7 := by
    have h := Equivalent.length e
    rw [blank_state,Finite.size] at h
    simpa [blank,n] using h.symm
  have vp : Proper (state p) := ⟨e.valid v.1,e.distinct v.2.1,e.irred v.2.2⟩
  have mem := normalized vp len (NumberedClear v num c) ((Emb.numbered num v).base v b)
  -- Identify the fixed-point vertex of this display. The two-component
  -- theorem chooses the target before any transcript is replayed.
  obtain ⟨z,h,eqz⟩ := Fixed.coverage p mem v cy e
  obtain ⟨i,route⟩ := Fixed.select h.valid
  obtain ⟨_,_,_,_,out,back⟩ := (h.follow i route).paths
  rw [←eqz,(Qwe.PaperExchange.SevenParity.rep_row i).1] at out back
  obtain ⟨as,t,path,_,eq⟩ := realize out vp.1 (s := s) (Equivalent.symm e)
  have vt := path.valid v.1
  have valid := Bare.valid (s := t) (t := state (rep i)) (Equivalent.symm eq) vt
  obtain ⟨bs,u,ret,_,endEq⟩ := realize back valid eq
  have cycle : Bare s u := Equivalent.trans e endEq
  have vu : Proper u := ⟨cycle.valid v.1,cycle.distinct v.2.1,cycle.irred v.2.2⟩
  obtain ⟨reg,_,_,d⟩ := Marked.frame_ok v.1 v.2.1
  obtain ⟨_,last,_⟩ := path_formula d v.1 (path.append ret)
  have close := cycle_rigid reg (Marked.connected_of_one_cycle v cy d reg) v vu d last cycle
  exact ⟨i,t,as,runs bs,path,⟨bs,u,ret,close.symm,Nat.le_refl _⟩,
    ⟨vt,path.distinct v.2.1,ret.irred vt vu.2.2⟩,eq⟩

private theorem via_clear (q : Marked.Q s) :
    ∃ i t as j, Path s as t ∧ Cost j t s ∧ Proper t ∧ Bare (state (rep i)) t := by
  obtain ⟨u,_,_,p,r,v,c,b,_,_⟩ := clear_both q.1 (base_of_Q q)
  have one : Marked.cycles u = 1 := by
    rw [Marked.cycles,←Marked.frame_eq (Linked.edge q.1 v (Cost.of_path p))]
    exact q.2.2.1
  obtain ⟨i,t,_,_,out,back,vt,e⟩ := paper_core v (p.length.symm.trans q.2.1) one c b
  exact ⟨i,t,_,_,p.append out,back.trans (Cost.of_path r),vt,e⟩

/-- Both directions up to signed renaming. No repetition of the loop is needed. -/
theorem paper_reduce_cost (q : Marked.Q s) :
    ∃ i t k j, Cost k s t ∧ Cost j t s ∧ Proper t ∧ Bare (state (rep i)) t := by
  obtain ⟨i,t,_,_,p,r,v,e⟩ := via_clear q
  exact ⟨i,t,_,_,Cost.of_path p,r,v,e⟩

/-- Compatibility with the path interface of Seven.reduce, which additionally
requires a return to the literal variable names and choices of signs. -/
theorem paper_reduce (q : Marked.Q s) :
    ∃ i t as bs, Path s as t ∧ Path t bs s ∧ Proper t ∧ Bare (state (rep i)) t := by
  obtain ⟨i,t,_,_,p,⟨_,_,r,h,_⟩,v,e⟩ := via_clear q
  obtain ⟨_,close⟩ := Paper.literal_of_equiv (p.append r) q.1.1 h.symm
  exact ⟨i,t,_,_,p,r.append close,v,e⟩

end Qwe.Rauzy.Seven
