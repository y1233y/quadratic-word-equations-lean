import Qwe.SevenToFive
import Qwe.Promote

/-! Reversible removal of tails while retaining a nonsingular five-name
projection. If the fifth name lies between the opposing heads we include a
sixth name in the exchange. Otherwise we use all five names directly. -/
namespace Qwe.Rauzy.Seven
open Select Inversion Promote
variable {s t : State}

private theorem extend_four (v : Proper s) (n : s.1.length = 5)
    (b : Base s) (full : Full (mat s) (names s.1)) : Five s := by
  obtain ⟨i,j,p⟩ := b
  have found : ∃ e ∈ names s.1, e ∉ [X s,Y s,i,j] := by
    apply Classical.byContradiction
    intro no
    have le := v.1.1.length_le_of_subset (l₂ := [X s,Y s,i,j])
      (fun e m => Classical.byContradiction fun out => no ⟨e,m,out⟩)
    simp [names,n] at le
  obtain ⟨e,m,ne⟩ := found
  simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at ne
  have o : Other s e := ⟨m,ne.1,ne.2.1⟩
  refine ⟨i,j,e,p,o,ne.2.2.1,ne.2.2.2,full.perm (Finite.perm_subset
    (five_nd v p o ne.2.2.1 ne.2.2.2) ?_ (by simp [names,n])).symm⟩
  intro k mk
  change k ∈ [X s,Y s,i,j] ++ [e] at mk
  rcases List.mem_append.mp mk with h | h
  · exact p.sub v h
  · obtain rfl := List.mem_singleton.mp h
    exact m

def Exchange6 : Prop := ∀ {s : State}, Proper s → s.1.length = 6 → Internal s →
  (∃ w, Arm s w) → ∃ t as bs, Path s as t ∧ Path t bs s ∧ Clear t ∧ Five t ∧
  as.length ≤ SmallSize.bound 6 ∧ bs.length ≤ SmallSize.bound 6


private theorem exchange_five (v : Proper s) (arm : ∃ w, Arm s w)
    (n : s.1.length = 5) (b : Base s) (f : Full (mat s) (names s.1)) :
    ∃ t as bs, Path s as t ∧ Path t bs s ∧ Clear t ∧ Five t ∧
      as.length ≤ SmallSize.bound 6 ∧ bs.length ≤ SmallSize.bound 6 := by
  obtain ⟨t,as,bs,p,q,c,base,le,le'⟩ := rev_five v n b arm
  have vt : Proper t := ⟨p.valid v.1,p.distinct v.2.1,q.irred (p.valid v.1) v.2.2⟩
  have one : Marked.cycles t = 1 := by
    rw [Marked.cycles,←Marked.frame_eq (Linked.edge v vt (Cost.of_path p))]
    exact one_cycle v f
  have full := full_of_one_cycle vt one
  have cap56 := SmallSize.bound_mono (by decide : 5 ≤ 6)
  exact ⟨t,as,bs,p,q,c,extend_four vt (p.length.symm.trans n) base full,
    Nat.le_trans le cap56,Nat.le_trans le' cap56⟩

/-- On lifting a cleared projection we keep a witness inside both
rows. In particular the next exchange, if needed, uses six names. -/
private theorem advance (v : Proper s) (pr : Marked.Projects s t) (vt : Proper t)
    (nz : tails t ≠ 0) (trip : ∃ u as bs, Path t as u ∧ Path u bs t ∧ Clear u ∧ Five u ∧
      as.length ≤ SmallSize.bound 6 ∧ bs.length ≤ SmallSize.bound 6) :
    ∃ w, Travel (SmallSize.bound 6) s w ∧ Travel (SmallSize.bound 6) w s ∧
      Proper w ∧ Internal w ∧ tails w < tails s := by
  obtain ⟨_,d,_,_,m⟩ := pr
  obtain ⟨u,as,bs,out,back,cl,f,a,b'⟩ := trip
  have vu : Proper u := ⟨out.valid vt.1,out.distinct vt.2.1,back.irred (out.valid vt.1) vt.2.2⟩
  have big : Valid (expandState d t) := by rw [m.exactRows]; exact v.1
  obtain ⟨xs,p,eq,_,x⟩ := m.lift v.1 out
  obtain ⟨ys,q,eq',_,y⟩ := back.lift d (p.valid v.1)
  rw [m.exactRows] at q
  have vw : Proper (expandState d u) :=
    ⟨p.valid v.1,p.distinct v.2.1,q.irred (p.valid v.1) v.2.2⟩
  have dec := tails_lift vt big out cl
  rw [m.exactRows] at dec
  refine ⟨_,⟨xs,p,?_,Nat.le_trans x (Nat.mul_le_mul_right _ a)⟩,
    ⟨ys,q,?_,Nat.le_trans y (Nat.mul_le_mul_right _ b')⟩,vw,
    (Emb.expand vu vw.1).internal vu (internal_of_clear vu cl f),by omega⟩
  · rw [eq]; exact Nat.le_trans (runs_le_length _) a
  · rw [eq']; exact Nat.le_trans (runs_le_length _) b'

private theorem add_one (B : Nat) {i j : Nat} (lt : i < j) : B * i + B ≤ B * j := by
  rw [←Nat.mul_succ]
  exact Nat.mul_le_mul_left _ lt

theorem six_only {s : State} (six : Exchange6) (v : Proper s) (b : Internal s) :
    ∃ t, Travel (SmallSize.bound 6 * tails s) s t ∧ Travel (SmallSize.bound 6 * tails s) t s ∧
      Proper t ∧ Clear t ∧ Five t := by
  by_cases c : Clear s
  · have go := (Travel.refl s).mono (Nat.zero_le (SmallSize.bound 6 * tails s))
    exact ⟨s,go,go,v,c,b.active.five⟩
  obtain ⟨r,pr,vr,nz,arm,n,i⟩ := next_six v b c
  obtain ⟨w,p,q,vw,bw,lt⟩ := advance v pr vr nz (six vr n i arm)
  obtain ⟨t,x,y,h⟩ := six_only six vw bw
  exact ⟨t,(p.trans x).mono (by rw [Nat.add_comm]; exact add_one _ lt),
    (y.trans q).mono (add_one _ lt),h⟩
termination_by tails s

/-- Lemma 30. First empty the tails of the given five-name projection,
then repeat the six-name construction at most twice the full length. -/
theorem remove_tails {s : State} (six : Exchange6) (v : Proper s) (b : ActiveFive s) :
    ∃ t, Travel (SmallSize.bound 6 * tails s) s t ∧ Travel (SmallSize.bound 6 * tails s) t s ∧
      Proper t ∧ Clear t ∧ Five t := by
  rcases first_five v b with i | ⟨r,pr,vr,nz,arm,n,h,f⟩
  · exact six_only six v i
  obtain ⟨w,p,q,vw,bw,lt⟩ := advance v pr vr nz (exchange_five vr arm n h f)
  obtain ⟨t,x,y,ok⟩ := six_only six vw bw
  exact ⟨t,(p.trans x).mono (by rw [Nat.add_comm]; exact add_one _ lt),
    (y.trans q).mono (add_one _ lt),ok⟩

end Qwe.Rauzy.Seven
