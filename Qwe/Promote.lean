import Qwe.PromoteLift
import Qwe.PromoteShape
import Qwe.SelectEntry

/-! Lemma 19(1). Starting at the two negative heads, find a
four-name projection and then a seven-name one. The lifting
argument bounds runs and also gives a bound on individual moves. -/
namespace Qwe.Rauzy.Promote
open Select Inversion

variable {s : State}

theorem project_seven_of_five (v : Proper s) (hi : 6 ≤ Marked.mu s) (c : Clear s) (f : Five s) :
    ∃ t, Marked.Projects s t ∧ Marked.Q t := by
  obtain ⟨i,j,e,p,m,ne,ne',full⟩ := f
  have sub : [X s,Y s,i,j,e] ⊆ names s.1 := by
    change [X s,Y s,i,j] ++ [e] ⊆ names s.1
    intro k mk
    rcases List.mem_append.mp mk with a|b
    · exact p.sub v a
    · obtain rfl := List.mem_singleton.mp b
      exact m.1
  have inc : [X s,Y s,i,j] ⊆ [X s,Y s,i,j,e] := by
    intro k mk
    exact List.mem_append_left [e] mk
  obtain ⟨t,pr,vt,n,_,b,reg⟩ := grow v hi c p sub (five_nd v p m ne ne') inc full (by simp)
  have q : Marked.Q t := ⟨vt,n,one_cycle vt reg,(visible_of_base vt b).projects vt.1 vt.2.1⟩
  exact ⟨t,pr,q⟩

theorem seven_of_five (v : Proper s) (hi : 6 ≤ Marked.mu s) (c : Clear s) (f : Five s) :
    Marked.seven s := by
  obtain ⟨t,pr,q⟩ := project_seven_of_five v hi c f
  exact ⟨t,t,t,[],[],pr,q.2.1,.nil _,q,.nil _,Equivalent.refl _⟩

theorem reach_seven (v : Proper s) (hi : 6 ≤ Marked.mu s) (c : Clear s) (b : Base s) :
    ∃ t, Travel 13 s t ∧ Proper t ∧ Marked.seven t := by
  obtain ⟨i,j,p⟩ := b
  obtain ⟨t,pr,vt,n,ct,bt,full⟩ := grow v hi c p (p.sub v) (p.nd v)
    (List.Subset.refl _) (p.full v) (by simp)
  obtain ⟨_,_,path,le,cl,f⟩ := case6 vt n ct bt full
  obtain ⟨w,go,vw,dec,vu,lift⟩ := lifted v pr vt path le cl
  have hw := Marked.high (.edge v vw go.cost) hi
  have z := (zero_iff_clear v).mpr c
  have cw : Clear w := (zero_iff_clear vw).mp (by omega)
  exact ⟨w,go,vw,seven_of_five vw hw cw (lift.five vu f)⟩

/-- Each opposing head is preceded by the other head and by both
internal names of P. This absorbs the two constant overheads. -/
theorem budget (v : Proper s) (b : Base s) :
    14 + (10 * tails s + 13) ≤ 20 * s.1.length := by
  obtain ⟨i,j,p⟩ := b
  have ui := u_ne p.one.1.1 (x_mem v) p.one.1.2.1
  have vi := v_ne v p.one.1.1 (y_mem v) p.one.1.2.2
  rw [u_zero v] at ui
  rw [v_zero v] at vi
  have up := p.up
  have dn := p.down
  have uj : U s j < U s (Y s) := p.two.2.1
  have vj : V s j < V s (X s) := p.two.2.2
  have len : s.1.length = s.2.length := by simpa [names] using v.1.2.length_eq
  have lt : U s (Y s) < s.1.length := by
    simpa [names,U] using List.idxOf_lt_length_of_mem (show Y s ∈ names s.1 from y_mem v)
  unfold tails
  omega

theorem promote (v : Proper s) (hi : 6 ≤ Marked.mu s) (vis : VisibleP s) :
    ∃ t, Travel (10 * tails s + 13) s t ∧ Proper t ∧ Marked.seven t := by
  obtain ⟨u,go,vu,c,b⟩ := clear_tails v (base_of_visible v vis)
  obtain ⟨t,more,vt,q⟩ := reach_seven vu (Marked.high (.edge v vu go.cost) hi) c b
  exact ⟨t,go.trans more,vt,q⟩

end Qwe.Rauzy.Promote

namespace Qwe.Rauzy.Marked
open Promote

theorem promotion : Promotion 20 := by
  intro _ s _ hi reg vis _
  obtain ⟨t,go,vt,q⟩ := promote reg.1 (high reg.2.2 hi) vis
  have le := budget reg.1 (base_of_visible reg.1 vis)
  exact ⟨t,vt,q,go.cost.mono (by omega)⟩

/-- An actual directed path. The endpoint already has a projection
in Q and does not require any additional change of variable names. -/
theorem entry_path {s : State} (v : Proper s) (hi : 6 ≤ mu s)
    (neg : BothNegative s) (fail : ¬conditionA s) :
    ∃ as t, Path s as t ∧ runs as ≤ 20 * s.1.length ∧ as.length ≤ 20 * s.1.length ^ 2 ∧
      Proper t ∧ seven t := by
  obtain ⟨as,u,p,r,n,vu,vis,_⟩ := entry_four v neg fail
  have first : Travel 14 s u := ⟨as,p,r,n⟩
  obtain ⟨t,more,vt,q⟩ := promote vu (high (.edge v vu first.cost) hi) vis
  have le := budget vu (base_of_visible vu vis)
  rw [←p.length] at le
  obtain ⟨bs,path,num,len⟩ := (first.trans more).mono le
  rw [Nat.mul_assoc,←Nat.pow_two] at len
  exact ⟨bs,t,path,num,len,vt,q⟩

theorem entry {a b : Nat} (le : a ≤ b) : (geometry a b le).Entry 20 := by
  intro _ s _ hi reg neg fail
  obtain ⟨_,t,p,r,_,vt,q⟩ := entry_path reg.1 (high reg.2.2 hi) neg fail
  exact ⟨t,vt,q,(Cost.of_path p).mono r⟩

variable {a b : Nat}

structure LargeClaims (le : a ≤ b) : Prop where
  connect : ∃ K, (geometry a b le).SameParity K
  representatives : ∃ K, (geometry a b le).Representatives K
  first : (geometry a b le).ExcludeEntry

theorem main_large {D : Nat} {le : a ≤ b} (dm : DayManea D) (claims : LargeClaims le) :
    (∃ C, Proposition11 C) ∧ (∃ L, CertificateBound L 15) :=
  main dm (le := le) ⟨⟨20,entry le⟩,claims.connect,claims.representatives,claims.first⟩

end Qwe.Rauzy.Marked
