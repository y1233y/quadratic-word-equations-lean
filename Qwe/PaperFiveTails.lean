import Qwe.PaperSingleChord
import Qwe.PaperFiveTour
import Qwe.PaperInnerSix
import Qwe.PaperShortTest

/-! Lemma 30. Empty the tails of the supplied five-name projection.
Once the fifth chord is internal, include one name on an arm. -/
namespace Qwe.Rauzy.PaperChord
open Select Promote Marked
variable {s t : State} {e i j : Nat}

private theorem clear_both (v : Proper s) (c : Clear s) (o : Other s e) : Both s e :=
  ⟨o,Nat.lt_of_le_of_ne (c.1 _ o.1) (u_ne o.1 (y_mem v) o.2.2),
    Nat.lt_of_le_of_ne (c.2 _ o.1) (v_ne v o.1 (x_mem v) o.2.1)⟩

theorem Twisted.inner_of_clear (h : Twisted s) (v : Proper s) (c : Clear s) : Inner s := by
  obtain ⟨i,j,e,p,o,a,b,same⟩ := h
  exact ⟨i,j,e,p,clear_both v c o,a,b,same⟩

theorem Inner.twisted (h : Inner s) : Twisted s := by
  obtain ⟨i,j,e,p,o,a,b,same⟩ := h
  exact ⟨i,j,e,p,o.1,a,b,same⟩

private theorem separate {w : Nat} (a : Arm s w) (b : Both s i) : w ≠ i := by
  rintro rfl
  exact a.2.elim (fun q => q.2 b.2.2) (fun q => q.1 b.2.1)

private theorem nonzero (v : Proper s) (a : Arm s e) : tails s ≠ 0 := by
  intro z
  exact separate a (clear_both v ((zero_iff_clear v).mp z) a.1) rfl


theorem next_six (v : Proper s) (p : Inner s) (n : ¬ Clear s) :
    ∃ t, Marked.Projects s t ∧ Proper t ∧ tails t ≠ 0 ∧
      (∃ w, Arm t w) ∧ t.1.length = 6 ∧ Inner t := by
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
  obtain ⟨t,pr,vt,perm,emb⟩ := h.pick v nd' (by simp) (by simp) (by simp) (by simp) inner'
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
  have same := full
  have a := (show Same t i j e ↔ Same s i j e by
    have up (a b) (ma : Mem t a) (mb : Mem t b) : U s a < U s b ↔ U t a < U t b := emb.u ma mb
    have dn (a b) (ma : Mem t a) (mb : Mem t b) : V s a < V s b ↔ V t a < V t b := emb.v ma mb
    have ne : Select.Neg s e ↔ Select.Neg t e := emb.neg me
    rw [Same,Same,ne,up _ _ sh.one.1.1 me,up _ _ me sh.two.1.1,
      dn _ _ sh.one.1.1 me,dn _ _ me sh.two.1.1])
  exact a.mpr same

/-- The input to the first exchange is a single oriented chord.
Keep the rank identification in order to pass its type through the path. -/
def OrientedFive (s : State) :=
  ∃ i j e, Shape s i j ∧ Other s e ∧ e ≠ i ∧ e ≠ j ∧ Same s i j e ∧
    (Same s i j e ↔ cycles s = 1)

private theorem exchange_five (v : Proper s) (arm : ∃ w, Arm s w)
    (n : s.1.length = 5) (oriented : OrientedFive s) :
    ∃ t as bs, Path s as t ∧ Path t bs s ∧ Clear t ∧ Twisted t ∧
      as.length ≤ SmallSize.bound 6 ∧ bs.length ≤ SmallSize.bound 6 := by
  obtain ⟨i,j,e,sh,_,_,_,same,rank⟩ := oriented
  obtain ⟨t,as,bs,p,q,c,base,le,le'⟩ := rev_five v n ⟨i,j,sh⟩ arm
  have vt : Proper t := ⟨p.valid v.1,p.distinct v.2.1,q.irred (p.valid v.1) v.2.2⟩
  have one : Marked.cycles t = 1 := by
    rw [Marked.cycles,←Marked.frame_eq (Linked.edge v vt (Cost.of_path p))]
    exact rank.mp same
  have cap56 := SmallSize.bound_mono (by decide : 5 ≤ 6)
  exact ⟨t,as,bs,p,q,c,single_chord vt (p.length.symm.trans n) c base one,
    Nat.le_trans le cap56,Nat.le_trans le' cap56⟩

/-- On lifting a cleared projection we keep a witness inside both
rows. In particular the next exchange, if needed, uses six names. -/
private theorem advance (v : Proper s) (pr : Marked.Projects s t) (vt : Proper t)
    (nz : tails t ≠ 0) (trip : ∃ u as bs, Path t as u ∧ Path u bs t ∧ Clear u ∧ Twisted u ∧
      as.length ≤ SmallSize.bound 6 ∧ bs.length ≤ SmallSize.bound 6) :
    ∃ w, Travel (SmallSize.bound 6) s w ∧ Travel (SmallSize.bound 6) w s ∧
      Proper w ∧ Inner w ∧ tails w < tails s := by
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
    (f.inner_of_clear vu cl).embed vu (Emb.expand vu vw.1),by omega⟩
  · rw [eq]; exact Nat.le_trans (runs_le_length _) a
  · rw [eq']; exact Nat.le_trans (runs_le_length _) b'

private theorem add_one (B : Nat) {i j : Nat} (lt : i < j) : B * i + B ≤ B * j := by
  rw [←Nat.mul_succ]
  exact Nat.mul_le_mul_left _ lt

theorem six_only {s : State} (v : Proper s) (b : Inner s) :
    ∃ t, Travel (SmallSize.bound 6 * tails s) s t ∧ Travel (SmallSize.bound 6 * tails s) t s ∧
      Proper t ∧ Clear t ∧ Twisted t := by
  by_cases c : Clear s
  · have go := (Travel.refl s).mono (Nat.zero_le (SmallSize.bound 6 * tails s))
    exact ⟨s,go,go,v,c,b.twisted⟩
  obtain ⟨r,pr,vr,nz,_,n,i⟩ := next_six v b c
  obtain ⟨w,p,q,vw,bw,lt⟩ := advance v pr vr nz (trip vr n i.twisted)
  obtain ⟨t,x,y,h⟩ := six_only vw bw
  exact ⟨t,(p.trans x).mono (by rw [Nat.add_comm]; exact add_one _ lt),
    (y.trans q).mono (add_one _ lt),h⟩
termination_by tails s

theorem first_five (v : Proper s) (h : Near.HasFive s) :
    Inner s ∨ ∃ t, Marked.Projects s t ∧ Proper t ∧ tails t ≠ 0 ∧
      (∃ w, Arm t w) ∧ t.1.length = 5 ∧ OrientedFive t := by
  obtain ⟨t,pr,vt,n,base,one⟩ := h.projection v
  by_cases clear : Clear t
  · have inner := (single_chord vt n clear base one).inner_of_clear vt clear
    exact .inl (inner.embed vt (pr.embedding v vt))
  obtain ⟨w,a⟩ := arm_of_not_clear vt clear
  obtain ⟨i,j,e,p,m,ni,nj,rank⟩ := FiveTour.of_arm vt n base ⟨w,a⟩
  exact .inr ⟨t,pr,vt,nonzero vt a,⟨w,a⟩,n,i,j,e,p,m,ni,nj,rank.mpr one,rank⟩

/-- Lemma 30. First empty the tails of the given five-name projection,
then repeat the six-name construction at most twice the full length. -/
theorem remove_tails {s : State} (v : Proper s) (b : Near.HasFive s) :
    ∃ t, Travel (SmallSize.bound 6 * tails s) s t ∧ Travel (SmallSize.bound 6 * tails s) t s ∧
      Proper t ∧ Clear t ∧ Twisted t := by
  rcases first_five v b with i | ⟨r,pr,vr,nz,arm,n,h⟩
  · exact six_only v i
  obtain ⟨w,p,q,vw,bw,lt⟩ := advance v pr vr nz (exchange_five vr arm n h)
  obtain ⟨t,x,y,ok⟩ := six_only vw bw
  exact ⟨t,(p.trans x).mono (by rw [Nat.add_comm]; exact add_one _ lt),
    (y.trans q).mono (add_one _ lt),ok⟩

end Qwe.Rauzy.PaperChord

namespace Qwe.Rauzy.Near
open Marked Promote Select
variable {s : State}

/-- Lemma 30 with the five-name cycle provided by Definition 31. -/
theorem cycle_round (v : Proper s) (high : 6 ≤ mu s) (hit : HasFive s) :
    ∃ t, Proper t ∧ seven t ∧ Travel (fiveCost * s.1.length) s t ∧
      Travel (fiveCost * s.1.length) t s := by
  obtain ⟨t,go,back,vt,c,f⟩ := PaperChord.remove_tails v hit
  have h := Marked.high (.edge v vt go.cost) high
  have cap : SmallSize.bound 6 * tails s ≤ fiveCost * s.1.length := by
    rw [fiveCost,Nat.mul_assoc]; exact Nat.mul_le_mul_left _ (tails_bound v)
  exact ⟨_,vt,f.seven vt h c,go.mono cap,back.mono cap⟩

end Qwe.Rauzy.Near
