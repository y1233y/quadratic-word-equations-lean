import Qwe.PaperLiteral
import Qwe.PaperFourSix

/-! §8.4. On any six-name restriction, the preceding tests transfer
to the original names, signs and directed gaps. The six-name paths
lift keeping all other pairs fixed, and the return path restores
the original state exactly. -/
namespace Qwe.Rauzy.PaperChord.Innermost
open Select Promote Marked Finite
variable {s t : State} {p : Local.Row} {f : Nat → Nat} {i j k z : Nat}

def ToSeven (s : State) := ∃ u as bs, Path s as u ∧ Path u bs s ∧
  Proper u ∧ seven u ∧ runs as ≤ SmallSize.bound 6 ∧ runs bs ≤ SmallSize.bound 6

private theorem realize_exchange (v : Proper t) (n : t.1.length = 6) (h : Bare t (state p))
    (ex : Exchange p) :
    ∃ u as bs, Path t as u ∧ Path u bs t ∧ Clear u ∧ Twisted u ∧
      as.length ≤ SmallSize.bound 6 ∧ bs.length ≤ SmallSize.bound 6 := by
  obtain ⟨_,_,_,_,_,q,_,_,out,back,clear,twist⟩ := ex
  have vp := h.proper v
  obtain ⟨as,w,pth,_,eq⟩ := realize out vp.1 (s := t) (Equivalent.symm h)
  have rev : Bare w (state q) := Equivalent.symm eq
  have vw := pth.valid v.1
  have valid := rev.valid vw
  have diff := rev.distinct (pth.distinct v.2.1)
  have vq : Proper (state q) := ⟨valid,diff,clear_irred valid diff clear⟩
  obtain ⟨_,num⟩ := Numbering.of_bare valid eq
  obtain ⟨_,u,ret,_,same⟩ := realize back valid eq
  have bare : Bare t u := Equivalent.trans h same
  obtain ⟨_,close⟩ := Paper.literal_return (pth.append ret) v.1 v.2.1 bare
  obtain ⟨_,go,lg⟩ := SmallSize.shorten v.1 pth
  obtain ⟨_,path,cap⟩ := SmallSize.shorten vw (ret.append close)
  rw [←pth.length,n] at cap
  rw [n] at lg
  exact ⟨w,_,_,go,path,NumberedClear vq num clear,twist.embed vq (Emb.numbered num vq),lg,cap⟩

private theorem lift_exchange (v : Proper s) (hi : 6 ≤ mu s) (cl : Clear s)
    (pr : Projects s t) (vt : Proper t) (n : t.1.length = 6)
    (h : Bare t (state p)) (ex : Exchange p) : ToSeven s := by
  obtain ⟨u,_,_,go,back,c,f,lg,lb⟩ := realize_exchange vt n h ex
  obtain ⟨_,d,_,_,m⟩ := pr
  have big : Valid (expandState d t) := by rw [m.exactRows]; exact v.1
  obtain ⟨xs,out,e,_⟩ := m.lift v.1 go
  obtain ⟨ys,ret,e',_⟩ := back.lift d (out.valid v.1)
  rw [m.exactRows] at ret
  have vu : Proper u :=
    ⟨go.valid vt.1,go.distinct vt.2.1,back.irred (go.valid vt.1) vt.2.2⟩
  have vw : Proper (expandState d u) :=
    ⟨out.valid v.1,out.distinct v.2.1,ret.irred (out.valid v.1) v.2.2⟩
  have dec := tails_lift vt big go c
  rw [m.exactRows,(zero_iff_clear v).mpr cl] at dec
  have cw := (zero_iff_clear vw).mp (by omega)
  have hw := high (.edge v vw (Cost.of_path out)) hi
  have z := (f.embed vu (Emb.expand vu vw.1)).seven vw hw cw
  exact ⟨_,xs,ys,out,ret,vw,z,by rw [e]; exact Nat.le_trans (runs_le_length _) lg,
    by rw [e']; exact Nat.le_trans (runs_le_length _) lb⟩

theorem three_iff (h : Emb s t f) (mi : Mem s i) (mj : Mem s j) (mk : Mem s k) :
    Three t (f i) (f j) (f k) ↔ Three s i j k := by
  simp only [Three,h.neg mk,h.u mi mk,h.u mk mi,h.u mk mj,h.u mj mk,
    h.v mi mk,h.v mk mi,h.v mk mj,h.v mj mk]

private theorem three_of_emb (v : Proper s) (h : Emb s t f) (ok : AllThree t) : AllThree s := by
  intro i j p k m a b
  apply (three_iff h p.one.1.1 p.two.1.1 m.1).mp
  exact ok _ _ (h.shape v p) _ (h.other m) (fun e => a (h.inj _ _ e)) (fun e => b (h.inj _ _ e))

theorem six (v : Proper s) (hi : 6 ≤ mu s) (cl : Clear s)
    (pr : Projects s t) (vt : Proper t) (n : t.1.length = 6) (c : Clear t) (base : Base t) :
    cycles t ≠ 1 ∨ AllThree t ∨ ToSeven s := by
  obtain ⟨p,h⟩ := represent vt.1
  have vp := h.proper vt
  obtain ⟨_,num⟩ := Numbering.of_bare vt.1 h
  have len : p.length = 6 := by
    have eq := Equivalent.length h
    rw [blank_state,Finite.size] at eq
    simpa [blank,n] using eq.symm
  have b := (Emb.numbered num vt).base vt base
  have r := Check.covers6 b (ends vp len (NumberedClear vt num c) b)
  rcases classify p r with blocked|three|route
  · exact .inl (blocked.excludes vt h)
  · exact .inr (.inl (three_of_emb vt (Emb.numbered num vt) three))
  · exact .inr (.inr (lift_exchange v hi cl pr vt n h route))

/-- The conditional exchange in §8.4. Given a single cycle, either both
pairs have path numbers differing by three, or the reversible exchange
and the same-direction pivot give a trip to a seven-marked state. -/
theorem conditional (v : Proper s) (hi : 6 ≤ mu s) (cl : Clear s)
    (pr : Projects s t) (vt : Proper t) (n : t.1.length = 6) (c : Clear t) (base : Base t)
    (one : cycles t = 1) : AllThree t ∨ ToSeven s :=
  (six v hi cl pr vt n c base).resolve_left (fun a => a one)

end Qwe.Rauzy.PaperChord.Innermost
