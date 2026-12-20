import Qwe.MarkerStep
import Qwe.AssemblyClaims

/-! Strong components of the contracted move graph. Each change of
winning side gives a directed edge from the new winner to the previous
one. Consequently any two active names can route to one another. -/
namespace Qwe.Rauzy.Markers

def Reach (s t : State) : Prop := ∃ as, Path s as t

def Edges (r : State) : Graph := fun i e j f =>
  ∃ s a t, Reach r s ∧ Move s a t ∧ Reach t r ∧ Dart s a i e j f

variable {s t u r : State} {a : Act} {as : List Act} {i j k : Nat}
  {b c e f : Bool} {E : Graph} {p q z : Port}

theorem Reach.refl (s : State) : Reach s s := ⟨[],.nil _⟩
theorem Reach.one (m : Move s a t) : Reach s t := ⟨[a],.cons m (.nil _)⟩

theorem Reach.trans (p : Reach s t) (q : Reach t u) : Reach s u := by
  obtain ⟨_,p⟩ := p
  obtain ⟨_,q⟩ := q
  exact ⟨_,p.append q⟩

theorem Reach.perm (p : Reach s t) : (names s.1).Perm (names t.1) := by
  obtain ⟨_,p⟩ := p
  exact p.order.1

theorem Reach.valid (p : Reach s t) (v : Valid s) : Valid t := by
  obtain ⟨_,p⟩ := p
  exact p.valid v

theorem Reach.distinct (p : Reach s t) (d : Distinct s) : Distinct t := by
  obtain ⟨_,p⟩ := p
  exact p.distinct d

theorem Reach.irred (p : Reach s t) (v : Valid s) (it : Irred t) : Irred s := by
  obtain ⟨_,p⟩ := p
  exact p.irred v it

theorem Dart.names_eq (d : Dart s a i e j f) (m : Move s a t) :
    a.2.winner = i ∧ a.2.loser = j := by
  obtain ⟨x,y,u,v,h,g,rfl,_,rfl,_⟩ := d
  rw [m.2]
  cases b : a.1 <;> simp [b,head] at h g <;> simp [event,h,g,names,Negative.event]

theorem Dart.inside (d : Dart s a i e j f) (v : Valid s) (diff : Distinct s) :
    i ∈ names s.1 ∧ j ∈ names s.1 ∧ i ≠ j := by
  obtain ⟨x,y,u,w,h,g,rfl,_,rfl,_⟩ := d
  obtain ⟨l,r,p,q,hp,hq,ne⟩ := diff
  change names s.1 = _ at hp
  change names s.2 = _ at hq
  cases b : a.1 <;> simp [b,head] at h g
  · rw [h] at hp
    rw [g] at hq
    have := (List.cons.inj hp).1
    have t := (List.cons.inj hq).1
    exact ⟨by simp [h,names],v.2.mem_iff.mpr (by simp [g,names]),fun z => ne (this.symm.trans (z.trans t))⟩
  · rw [g] at hp
    rw [h] at hq
    have := (List.cons.inj hp).1
    have t := (List.cons.inj hq).1
    exact ⟨v.2.mem_iff.mpr (by simp [h,names]),by simp [g,names],fun z => ne (this.symm.trans (z.symm.trans t))⟩

theorem Edges.inside (h : Edges r i e j f) (v : Valid r) (ds : Distinct r) :
    i ∈ names r.1 ∧ j ∈ names r.1 ∧ i ≠ j := by
  obtain ⟨s,a,t,out,step,_,dart⟩ := h
  obtain ⟨hi,hj,ne⟩ := dart.inside (out.valid v) (out.distinct ds)
  exact ⟨out.perm.mem_iff.mpr hi,out.perm.mem_iff.mpr hj,ne⟩

theorem Route.trans (l : Route E p q) (h : Route E q z) : Route E p z := by
  obtain ⟨_,l⟩ := l
  induction l with
  | done a =>
    obtain ⟨_,t⟩ := h
    exact ⟨_,.via a t⟩
  | via a _ ih =>
    obtain ⟨_,t⟩ := ih h
    exact ⟨_,.via a t⟩

theorem Route0.trans (l : Route0 E p q) (h : Route0 E q z) : Route0 E p z := by
  rcases l with rfl|l
  · exact h
  rcases h with rfl|h
  · exact .inr l
  exact .inr (l.trans h)

def Heads (s : State) (i : Nat) :=
  (names s.1).head? = some i ∨ (names s.2).head? = some i

theorem persists (m : Move s a t) : Heads t a.2.winner := by
  rw [m.2]
  rcases a with ⟨b,r⟩
  have step : Turn s b t := m.1
  cases step with
  | top w _ | bottom w _ => cases w <;> simp [Heads,event,names,Negative.event]

theorem has_dart (m : Move s a t) : ∃ e f, Dart s a a.2.winner e a.2.loser f := by
  rw [m.2]
  rcases a with ⟨b,r⟩
  have step : Turn s b t := m.1
  cases step with
  | top w _ | bottom w _ =>
    cases w <;> exact ⟨_,_,_,_,_,_,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem head_option (m : Move s a t) (h : Heads s i) : i = a.2.winner ∨ i = a.2.loser := by
  rw [m.2]
  rcases a with ⟨b,r⟩
  have step : Turn s b t := m.1
  cases step with
  | top w _ | bottom w _ =>
    cases w <;> simp only [Heads,names,List.map_cons,List.head?_cons,Option.some.injEq] at h <;>
      rcases h with rfl|rfl <;> first | exact .inl rfl | exact .inr rfl

theorem change (s₀ : Reach r s) (m : Move s a t) (t₀ : Reach t r) (h : Heads s i)
    (b : Bool) : ∃ c, Route0 (Edges r) (a.2.winner,b) (i,c) := by
  rcases head_option m h with rfl|rfl
  · exact ⟨_,.inl rfl⟩
  obtain ⟨e,f,d⟩ := has_dart m
  refine ⟨b ^^ e ^^ f,.inr ⟨_,.done ⟨e,f,⟨s,a,t,s₀,m,t₀,d⟩,?_⟩⟩⟩
  cases b <;> cases e <;> cases f <;> rfl

private theorem backwards (p : Path s as t) (s₀ : Reach r s) (h : Heads s i)
    (m : Move t a u) (u₀ : Reach u r) (b : Bool) :
    ∃ c, Route0 (Edges r) (a.2.winner,b) (i,c) := by
  induction p generalizing i with
  | nil => exact change s₀ m u₀ h b
  | @cons x y z k ks one rest ih =>
    have ret := Reach.trans (show Reach y z from ⟨_,rest⟩) ((Reach.one m).trans u₀)
    obtain ⟨d,r₁⟩ := ih (s₀.trans (.one one)) (persists one) m
    obtain ⟨e,r₂⟩ := change s₀ one ret h d
    exact ⟨e,r₁.trans r₂⟩

/-- Concatenate one excursion per active winner. A path from the
base to the source of its winning move and a path back always
exist in this strong component. -/
private theorem excursions (r : State) (ns : List Nat) :
    ∃ walk, Path r walk r ∧ ∀ i ∈ ns, Active (Edges r) i →
      ∃ a ∈ walk, a.2.winner = i := by
  induction ns with
  | nil => exact ⟨[],.nil r,by simp⟩
  | cons i ns ih =>
    obtain ⟨walk,loop,cover⟩ := ih
    by_cases active : Active (Edges r) i
    · obtain ⟨e,j,f,s,a,t,⟨go,p⟩,m,⟨back,q⟩,dart⟩ := active
      refine ⟨_,(p.append (.cons m q)).append loop,?_⟩
      intro z hz act
      rcases List.mem_cons.mp hz with rfl|hit
      · exact ⟨a,List.mem_append_left _ (List.mem_append_right _ List.mem_cons_self),
          (dart.names_eq m).1⟩
      · obtain ⟨c,h,w⟩ := cover z hit act
        exact ⟨c,List.mem_append_right _ h,w⟩
    · refine ⟨walk,loop,?_⟩
      intro z hz act
      exact cover z ((List.mem_cons.mp hz).resolve_left (fun eq => active (eq ▸ act))) act

theorem closed_walk (v : Valid r) (d : Distinct r) :
    ∃ walk, Path r walk r ∧ ∀ i, Active (Edges r) i →
      ∃ a ∈ walk, a.2.winner = i := by
  obtain ⟨walk,loop,cover⟩ := excursions r (names r.1)
  refine ⟨walk,loop,?_⟩
  intro i act
  obtain ⟨e,j,f,h⟩ := act
  exact cover i (h.inside v d).1 ⟨e,j,f,h⟩

private theorem at_winner (p : Path s as t) (hit : a ∈ as) :
    ∃ x y us vs, Path s us x ∧ Move x a y ∧ Path y vs t ∧ as = us ++ a :: vs := by
  induction p with
  | nil => contradiction
  | cons m _ ih =>
    rcases List.mem_cons.mp hit with rfl|hit
    · exact ⟨_,_,[],_,.nil _,m,by assumption,rfl⟩
    · obtain ⟨x,y,us,vs,l,u,h,rfl⟩ := ih hit
      exact ⟨x,y,_::us,vs,.cons m l,u,h,rfl⟩

/-- Read the winner changes backwards in cyclic order. Follow the
suffix after the chosen win by j and the prefix up to the chosen win
by i. A repeated winner contributes no edge. -/
theorem cyclic_route (loop : Path r as r)
    (hi : ∃ a ∈ as, a.2.winner = i) (hj : ∃ a ∈ as, a.2.winner = j)
    (ne : i ≠ j) (b : Bool) : ∃ c, Route (Edges r) (i,b) (j,c) := by
  obtain ⟨a,ma,rfl⟩ := hi
  obtain ⟨z,mz,rfl⟩ := hj
  obtain ⟨s,t,_,_,go,m,back,_⟩ := at_winner loop ma
  obtain ⟨x,y,_,_,out,n,ret,_⟩ := at_winner loop mz
  obtain ⟨c,e⟩ := backwards (ret.append go) ⟨_,out.append (.cons n (.nil _))⟩
    (persists n) m ⟨_,back⟩ b
  exact ⟨c,e.resolve_left (fun eq => ne (Prod.mk.inj eq).1)⟩

theorem connected (hi : Active (Edges r) i) (hj : Active (Edges r) j)
    (ne : i ≠ j) (b : Bool) : ∃ c, Route (Edges r) (i,b) (j,c) := by
  obtain ⟨_,loop,cover⟩ := excursions r [i,j]
  exact cyclic_route loop (cover i (by simp) hi) (cover j (by simp) hj) ne b

def Multiple (E : Graph) : Prop := ∃ i j, Active E i ∧ Active E j ∧ i ≠ j

theorem network (v : Valid r) (d : Distinct r) (many : Multiple (Edges r)) :
    Network (Edges r) (names r.1) := by
  refine ⟨fun h => h.inside v d,?_⟩
  obtain ⟨_,loop,cover⟩ := closed_walk v d
  intro i act b
  obtain ⟨j,k,hj,hk,ne⟩ := many
  have other : ∃ j, Active (Edges r) j ∧ i ≠ j := by
    by_cases hi : i = k
    · exact ⟨j,hj,hi.symm ▸ Ne.symm ne⟩
    · exact ⟨k,hk,hi⟩
  obtain ⟨l,hl,il⟩ := other
  obtain ⟨c,p⟩ := cyclic_route loop (cover i act) (cover l hl) il b
  obtain ⟨e,q⟩ := cyclic_route loop (cover l hl) (cover i act) (Ne.symm il) c
  have loop := p.trans q
  by_cases eq : e = b
  · rwa [eq] at loop
  · have f := complement loop
    have k : (!b) = e ∧ (!e) = b := by cases b <;> cases e <;> simp_all
    rw [flip,flip,k.1,k.2] at f
    exact loop.trans f

end Qwe.Rauzy.Markers
