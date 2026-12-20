import Qwe.FiveChoiceDefs
import Qwe.PromoteLift

/-! Retaining a full five-name principal block during tail removal.
If its extra name is on an arm, the five names already suffice.
Otherwise retain an arm as a sixth name. -/
namespace Qwe.Rauzy.Promote
open Select Inversion

variable {s t : State} {f : Nat → Nat} {e i j : Nat}

theorem Internal.active (a : Internal s) : ActiveFive s := by
  obtain ⟨i,j,e,h,b,ne,ne',full⟩ := a
  exact ⟨i,j,e,h,b.1,inside_both b,ne,ne',full⟩

theorem ActiveFive.five (a : ActiveFive s) : Five s := by
  obtain ⟨i,j,e,h,o,_,ne,ne',full⟩ := a
  exact ⟨i,j,e,h,o,ne,ne',full⟩

private theorem clear_both (v : Proper s) (c : Clear s) (o : Other s e) : Both s e :=
  ⟨o,Nat.lt_of_le_of_ne (c.1 _ o.1) (u_ne o.1 (y_mem v) o.2.2),
    Nat.lt_of_le_of_ne (c.2 _ o.1) (v_ne v o.1 (x_mem v) o.2.1)⟩

theorem internal_of_clear (v : Proper s) (c : Clear s) (a : Five s) : Internal s := by
  obtain ⟨i,j,e,h,o,ne,ne',full⟩ := a
  exact ⟨i,j,e,h,clear_both v c o,ne,ne',full⟩

theorem active_of_clear (v : Proper s) (c : Clear s) (a : Five s) : ActiveFive s :=
  (internal_of_clear v c a).active

private theorem send_full (h : Emb s t f) (v : Proper s) (p : Shape s i j) (o : Other s e)
    (full : Full (mat s) [X s,Y s,i,j,e]) :
    Full (mat t) [X t,Y t,f i,f j,f e] := by
  have sub : ∀ z ∈ [X s,Y s,i,j,e], Mem s z := by
    simp [x_mem v,y_mem v,p.one.1.1,p.two.1.1,o.1]
  rw [h.x,h.y]
  exact full.map (f := f) (fun _ m _ n => h.matrix (sub _ m) (sub _ n))

theorem Emb.internal (h : Emb s t f) (v : Proper s) (a : Internal s) : Internal t := by
  obtain ⟨i,j,e,p,b,ne,ne',full⟩ := a
  exact ⟨f i,f j,f e,h.shape v p,h.both v b,fun eq => ne (h.inj _ _ eq),
    fun eq => ne' (h.inj _ _ eq),send_full h v p b.1 full⟩

theorem Emb.active (h : Emb s t f) (v : Proper s) (a : ActiveFive s) : ActiveFive t := by
  obtain ⟨i,j,e,p,o,inside,ne,ne',full⟩ := a
  refine ⟨f i,f j,f e,h.shape v p,h.other o,⟨h.mem o.1,?_⟩,
    fun eq => ne (h.inj _ _ eq),fun eq => ne' (h.inj _ _ eq),send_full h v p o full⟩
  intro out
  rw [Outer,Left,Right,h.x,h.y,h.u o.1 (y_mem v),h.v o.1 (x_mem v)] at out
  exact inside.2 ⟨o,out.2⟩

private theorem classify (o : Other s e) (inside : Inside s e) : Arm s e ∨ Both s e := by
  by_cases l : Left s e
  · by_cases r : Right s e
    · exact .inr ⟨o,l,r⟩
    · exact .inl ⟨o,.inl ⟨l,r⟩⟩
  · exact .inl ⟨o,.inr ⟨l,Classical.byContradiction (fun r => inside.2 ⟨o,l,r⟩)⟩⟩

private theorem separate {w : Nat} (a : Arm s w) (b : Both s i) : w ≠ i := by
  rintro rfl
  exact a.2.elim (fun q => q.2 b.2.2) (fun q => q.1 b.2.1)

private theorem nonzero (v : Proper s) (a : Arm s e) : tails s ≠ 0 := by
  intro z
  exact separate a (clear_both v ((zero_iff_clear v).mp z) a.1) rfl


/-- The five-name projection has either already cleared both tails,
or a single application of the five-name exchange is possible. -/
theorem first_five (v : Proper s) (p : ActiveFive s) :
    Internal s ∨ ∃ t, Marked.Projects s t ∧ Proper t ∧ tails t ≠ 0 ∧
      (∃ w, Arm t w) ∧ t.1.length = 5 ∧ Base t ∧ Full (mat t) (names t.1) := by
  obtain ⟨i,j,e,h,o,m,ne,ne',full⟩ := p
  have nd := five_nd v h o ne ne'
  have inner : ∀ z ∈ [X s,Y s,i,j,e], Inside s z := by
    have hx : Inside s (X s) := ⟨x_mem v,fun q => q.1.2.1 rfl⟩
    have hy : Inside s (Y s) := ⟨y_mem v,fun q => q.1.2.2 rfl⟩
    simp [hx,hy,inside_both h.one,inside_both h.two,m]
  rcases classify o m with a|b
  · obtain ⟨t,pr,vt,perm,emb⟩ := pick v nd (by simp) (by simp) inner
    have sh := emb.pull vt h (perm.mem_iff.mpr (by simp)) (perm.mem_iff.mpr (by simp))
    have arm := emb.pull_arm vt (perm.mem_iff.mpr (by simp)) a
    exact .inr ⟨t,pr,vt,nonzero vt arm,⟨_,arm⟩,by simpa [names] using perm.length_eq,
      ⟨_,_,sh⟩,(full.perm perm.symm).replace (fun _ u _ w => (emb.matrix u w).symm)⟩
  · exact .inl ⟨i,j,e,h,b,ne,ne',full⟩

/-- Once the current same-direction pair is inside both rows, keep
it and add one name occurring in just one tail. -/
theorem next_six (v : Proper s) (p : Internal s) (n : ¬ Clear s) :
    ∃ t, Marked.Projects s t ∧ Proper t ∧ tails t ≠ 0 ∧
      (∃ w, Arm t w) ∧ t.1.length = 6 ∧ Internal t := by
  obtain ⟨i,j,e,h,b,ne,ne',full⟩ := p
  have o := b.1
  have m := inside_both b
  have nd := five_nd v h o ne ne'
  have inner : ∀ z ∈ [X s,Y s,i,j,e], Inside s z := by
    have hx : Inside s (X s) := ⟨x_mem v,fun q => q.1.2.1 rfl⟩
    have hy : Inside s (Y s) := ⟨y_mem v,fun q => q.1.2.2 rfl⟩
    simp [hx,hy,inside_both h.one,inside_both h.two,m]
  obtain ⟨w,a⟩ := arm_of_not_clear v n
  have nd' : (w::[X s,Y s,i,j,e]).Nodup := List.nodup_cons.mpr
    ⟨by simp [a.1.2.1,a.1.2.2,separate a h.one,separate a h.two,separate a b],nd⟩
  have inner' : ∀ z ∈ w::[X s,Y s,i,j,e], Inside s z := by
    intro z hz
    rcases List.mem_cons.mp hz with rfl|hit
    · exact inside_arm a
    · exact inner z hit
  obtain ⟨t,pr,vt,perm,emb⟩ := pick v nd' (by simp) (by simp) inner'
  have sh := emb.pull vt h (perm.mem_iff.mpr (by simp)) (perm.mem_iff.mpr (by simp))
  have arm := emb.pull_arm vt (perm.mem_iff.mpr (by simp)) a
  have me : Mem t e := perm.mem_iff.mpr (by simp)
  have x : X s = X t := emb.x
  have y : Y s = Y t := emb.y
  have bt : Both t e := by
    rw [Both,Other,Left,Right,x,y] at b
    exact ⟨⟨me,b.1.2⟩,(emb.u me (y_mem vt)).mp b.2.1,(emb.v me (x_mem vt)).mp b.2.2⟩
  refine ⟨t,pr,vt,nonzero vt arm,⟨_,arm⟩,by simpa [names] using perm.length_eq,
    i,j,e,sh,bt,ne,ne',?_⟩
  have sub : [X s,Y s,i,j,e] ⊆ names t.1 := fun _ h =>
    perm.mem_iff.mpr (List.mem_cons_of_mem _ h)
  rw [← x,← y]
  exact full.replace (fun _ u _ w => (emb.matrix (sub u) (sub w)).symm)

end Qwe.Rauzy.Promote
