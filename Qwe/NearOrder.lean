import Qwe.PaperTripleCheck
namespace Qwe.Rauzy.Near
open Select Finite Promote Marked
variable {s t : State} {a b i j x y : Nat} {f : Nat → Nat}

theorem band_embed (h : Emb s t f) (p : Shape s i j) (m : Other s x) :
    band t (f i) (f j) (f x) = band s i j x := by
  have inj (u v : Nat) : f u = f v ↔ u = v := ⟨h.inj u v,congrArg _⟩
  have neg : Negative.negative (forget t) (f x) = Negative.negative (forget s) x :=
    Bool.eq_iff_iff.mpr (h.neg m.1)
  simp only [band,inj,neg,h.u m.1 p.one.1.1,h.u m.1 p.two.1.1,h.v m.1 p.one.1.1]

theorem pair_embed (h : Emb s t f) (mx : Other s x) (my : Other s y) :
    RegularPair t a b (f x) (f y) ↔ RegularPair s a b x y := by
  simp only [RegularPair,h.neg mx.1,h.u mx.1 my.1,h.v mx.1 my.1,h.v my.1 mx.1]

theorem ordered_of_emb (v : Proper s) (h : Emb s t f) (o : Ordered t) : Ordered s := by
  intro i j p x y mx my
  have k := o _ _ (h.shape v p) _ _ (h.other mx) (h.other my)
  rw [band_embed h p mx,band_embed h p my] at k
  exact (pair_embed h mx my).mp k

def Far (s : State) :=
  ¬ ∃ z, Proper z ∧ seven z ∧ Cost ((fiveCost+12)*s.1.length) z s

theorem ordered_six (v : Proper s) (hi : 6 ≤ mu s) (far : Far s)
    (pr : Projects s t) (vt : Proper t) (size : t.1.length = 6) (c : Clear t) (base : Base t) :
    Ordered t := by
  obtain ⟨p,h⟩ := represent vt.1
  have vp := h.proper vt
  obtain ⟨_,num⟩ := Numbering.of_bare vt.1 h
  have n : p.length = 6 := by
    have eq := Equivalent.length h
    rw [blank_state,Finite.size] at eq
    simpa [blank,size] using eq.symm
  have b := (Emb.numbered num vt).base vt base
  have r := Check.covers6 b (ends vp n (NumberedClear vt num c) b)
  obtain ⟨_,_,ok⟩ := extract check6 p r
  rcases actual ok with first|⟨_,second⟩
  · exact False.elim (far (from_five v hi pr (Equivalent.symm h) first))
  · exact ordered_of_emb vt (Emb.numbered num vt) second

theorem triple_forbidden {p : Local.Row} (v : Proper s) (hi : 6 ≤ mu s) (far : Far s)
    (pr : Projects s t) (eq : Bare (state p) t) : p ∉ triples := by
  exact fun req => far (TripleCheck.lift v hi pr eq req)

private theorem fill {l q : List Nat} {n : Nat} (nd : l.Nodup) (le : n ≤ l.length)
    (sub : q ⊆ l) (size : q.length ≤ n) :
    ∃ r : List Nat, r.Nodup ∧ q ⊆ r ∧ r ⊆ l ∧ r.length = n := by
  let small := l.filter (fun i => decide (i ∈ q))
  have a : small.Nodup := nd.filter _
  have b : small ⊆ q := fun _ m => of_decide_eq_true (List.mem_filter.mp m).2
  have c : small.length ≤ n := Nat.le_trans (a.length_le_of_subset b) size
  suffices ∀ r : List Nat, r.Nodup → r ⊆ l → r.length ≤ n →
      ∃ z : List Nat, z.Nodup ∧ r ⊆ z ∧ z ⊆ l ∧ z.length = n by
    obtain ⟨z,h,inc,e,f⟩ := this small a (fun _ m => (List.mem_filter.mp m).1) c
    exact ⟨z,h,fun _ m => inc (List.mem_filter.mpr ⟨sub m,decide_eq_true m⟩),e,f⟩
  intro r d sm len
  induction z : n - r.length generalizing r with
  | zero => exact ⟨r,d,List.Subset.refl _,sm,by omega⟩
  | succ k ih =>
    have hit : ∃ e ∈ l, e ∉ r := by
      apply Classical.byContradiction
      intro no
      have p : l ⊆ r := fun e m => Classical.byContradiction fun h => no ⟨e,m,h⟩
      have := nd.length_le_of_subset p
      omega
    obtain ⟨e,m,h⟩ := hit
    have next : e::r ⊆ l := by
      intro x hx
      rcases List.mem_cons.mp hx with rfl|mem
      · exact m
      · exact sm mem
    obtain ⟨w,dw,inc,f,g⟩ := ih (e::r) (List.nodup_cons.mpr ⟨h,d⟩) next
      (by rw [List.length_cons]; omega) (by rw [List.length_cons]; omega)
    exact ⟨w,dw,fun _ j => inc (List.mem_cons_of_mem _ j),f,g⟩

/-- Any two internal names and any witness to P fit simultaneously
inside a six-name restriction. Its order constraints transfer back. -/
theorem ordered (v : Proper s) (hi : 6 ≤ mu s) (far : Far s) (cl : Clear s) : Ordered s := by
  intro i j sh x y mx my
  have size : 6 ≤ (names s.1).length := by
    rw [mu_eq v.1 v.2.1] at hi
    rw [names,List.length_map]; omega
  have inc : [X s,Y s,i,j,x,y] ⊆ names s.1 := by
    simp [List.cons_subset]
    exact ⟨x_mem v,y_mem v,sh.one.1.1,sh.two.1.1,mx.1,my.1⟩
  obtain ⟨r,d,h,sub,len⟩ := fill v.1.1 size inc (by simp)
  obtain ⟨t,pr,vt,perm,e⟩ := pick v d (h (by simp)) (h (by simp))
    (fun k m => cl.inside v k (sub m))
  have p := e.pull vt sh (perm.mem_iff.mpr (h (by simp))) (perm.mem_iff.mpr (h (by simp)))
  have tx : X s = X t := e.x
  have ty : Y s = Y t := e.y
  have a : Other t x := ⟨perm.mem_iff.mpr (h (by simp)),tx ▸ ty ▸ mx.2⟩
  have b : Other t y := ⟨perm.mem_iff.mpr (h (by simp)),tx ▸ ty ▸ my.2⟩
  have ord := ordered_six v hi far pr vt (by simpa [names] using perm.length_eq.trans len)
    (e.pull_clear vt cl) ⟨_,_,p⟩
  have z := (pair_embed e a b (a := band t i j x) (b := band t i j y)).mpr (ord _ _ p _ _ a b)
  rw [←band_embed e p a,←band_embed e p b] at z
  exact z
end Qwe.Rauzy.Near
