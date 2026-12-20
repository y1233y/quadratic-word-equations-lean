import Qwe.SevenCheck
import Qwe.InvColorFull
import Qwe.ReversibleClear
import Qwe.PromoteShape
import Qwe.CycleRigid

/-! From a bare certificate to a path on a fixed, labelled cycle.
Rigidity of the rooted cycle will restore the directed gaps. -/
namespace Qwe.Rauzy.Seven
open Select Finite Inversion Promote Diagram

variable {p : Local.Row} {s t : State}

theorem normalized (v : Proper (state p)) (n : p.length = 7)
    (c : Clear (state p)) (b : Base (state p)) : p ∈ (Entry.orders 5).flatMap rows := by
  have top : names (state p).1 = (1::[2,3,4,5,6]) ++ [7] := by
    simp only [state,pair,row_names,indices_top,n]; rfl
  obtain ⟨m,rfl,ord⟩ := ends_given v (by omega) top c b
  let l := m.map Int.natAbs
  have pos : ∀ i ∈ l, i ≠ 0 := by
    intro i hi e
    subst i
    exact (by decide : 0 ∉ [2,3,4,5,6]) (ord.mem_iff.mp hi)
  have adj : (l.map Nat.pred).map Nat.succ = l := by
    rw [List.map_map]
    calc
      _ = l.map id := List.map_congr_left (fun i hi => Nat.succ_pred (pos _ hi))
      _ = l := List.map_id _
  have perm : (l.map Nat.pred).Perm (Local.indices 5) := ord.map Nat.pred
  refine List.mem_flatMap.mpr ⟨_,Entry.included_order perm,List.mem_filter.mpr
    ⟨List.mem_map.mpr ⟨m,?_,rfl⟩,Check.hasBase_yes b⟩⟩
  rw [adj]
  exact Check.signs_cover m

theorem base_of_Q (h : Marked.Q s) : Base s := by
  obtain ⟨u,⟨k,d,a,b,m⟩,eq⟩ := h.2.2.2
  apply base_of_visible h.1
  refine ⟨k,a,b,?_⟩
  rwa [Bare,m.blank_restrict]

theorem core (all : Checked (Entry.orders 5) 412 476 1406)
    (v : Proper s) (n : s.1.length = 7) (cy : Marked.cycles s = 1)
    (c : Clear s) (b : Base s) :
    ∃ i t as bs, Path s as t ∧ Path t bs s ∧ Proper t ∧ Bare (state (rep i)) t ∧
      as.length ≤ 36 := by
  obtain ⟨p,e⟩ := represent v.1
  obtain ⟨_,num⟩ := Numbering.of_bare v.1 e
  have len : p.length = 7 := by
    have h := Equivalent.length e
    rw [blank_state,Finite.size] at h
    simpa [blank,n] using h.symm
  have vp : Proper (state p) := ⟨e.valid v.1,e.distinct v.2.1,e.irred v.2.2⟩
  have mem := normalized vp len (NumberedClear v num c) ((Emb.numbered num v).base v b)
  obtain ⟨i,_,_,out,back,lo,_⟩ := all.1 p mem
    (NumberedFull num v (full_of_one_cycle v cy))
  obtain ⟨as,t,path,l,eq⟩ := realize out vp.1 (s := s) (Equivalent.symm e)
  have vt := path.valid v.1
  have valid := Bare.valid (s := t) (t := state (rep i)) (Equivalent.symm eq) vt
  obtain ⟨_,u,ret,_,endEq⟩ := realize back valid eq
  have cycle : Bare s u := Equivalent.trans e endEq
  obtain ⟨_,_,_,_,close,_,_⟩ := (path.append ret).round_trip v.1 cycle
  have undo := ret.append close
  exact ⟨i,t,_,_,path,undo,⟨vt,path.distinct v.2.1,undo.irred vt v.2.2⟩,eq,by rwa [l]⟩

theorem reduce (all : Checked (Entry.orders 5) 412 476 1406) (q : Marked.Q s) :
    ∃ i t as bs, Path s as t ∧ Path t bs s ∧ Proper t ∧ Bare (state (rep i)) t := by
  obtain ⟨u,_,_,p,r,v,c,b,_,_⟩ := clear_both q.1 (base_of_Q q)
  have one : Marked.cycles u = 1 := by
    rw [Marked.cycles,←Marked.frame_eq (Linked.edge q.1 v (Cost.of_path p))]
    exact q.2.2.1
  obtain ⟨i,t,_,_,out,back,vt,e,_⟩ := core all v (p.length.symm.trans q.2.1) one c b
  exact ⟨i,t,_,_,p.append out,back.append r,vt,e⟩

theorem cap {k : Nat} (v : Valid s) (n : s.1.length = 7) (go : Cost k s t) :
    Cost (SmallSize.bound 7) s t := by
  obtain ⟨_,u,p,e,_⟩ := go
  obtain ⟨as,ps,le⟩ := SmallSize.shorten v p
  rw [n] at le
  exact ⟨as,u,ps,e,Nat.le_trans (runs_le_length _) le⟩

end Qwe.Rauzy.Seven
