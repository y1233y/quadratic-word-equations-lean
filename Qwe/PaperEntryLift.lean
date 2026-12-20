import Qwe.PaperChordDirection
import Qwe.PaperEntryCut
import Qwe.Promote
import Qwe.ReversibleClear

/-! Apply the very same winning rows to arbitrary names and directed gaps.
The witnesses for regular five-name exchanges are bidirectional.
Only the final fourteen moves of §10.3 need a forward path alone. -/
namespace Qwe.Rauzy.PaperEntry
open Promote Select Finite PaperChord
variable {s : State} {p q : Local.Row} {d : Nat}

private theorem asRow (v : Proper s) :
    ∃ p f, p.length = s.1.length ∧ Proper (state p) ∧
      Bare (state p) s ∧ Numbering s (state p) f := by
  obtain ⟨p,e⟩ := represent v.1
  obtain ⟨f,n⟩ := Numbering.of_bare v.1 e
  have len : p.length = s.1.length := by
    have le := Equivalent.length e
    rw [blank_state,Finite.size] at le
    simpa [blank] using le.symm
  exact ⟨p,f,len,⟨e.valid v.1,e.distinct v.2.1,e.irred v.2.2⟩,Equivalent.symm e,n⟩

private theorem asPath {limit : Nat} {goal : State → Prop} (v : Proper s) (vp : Proper (state p))
    (rep : Bare (state p) s) (path : Local.Path p d q) (le : d ≤ limit)
    (clear : Clear (state q))
    (target : goal (state q))
    (preserve : ∀ {t : State} {f : Nat → Nat}, Emb (state q) t f →
      Proper (state q) → goal (state q) → goal t) :
    ∃ as t, Path s as t ∧ as.length ≤ limit ∧ Clear t ∧ goal t := by
  obtain ⟨as,t,actual,len,e⟩ := realize path vp.1 rep
  have back : Bare t (state q) := Equivalent.symm e
  have valid := back.valid (actual.valid v.1)
  have diff := back.distinct (actual.distinct v.2.1)
  have ok : Proper (state q) := ⟨valid,diff,clear_irred valid diff clear⟩
  obtain ⟨_,n⟩ := Numbering.of_bare valid e
  exact ⟨as,t,actual,by rwa [len],NumberedClear ok n clear,preserve (Emb.numbered n ok) ok target⟩

/-- The outward leg of the labelled exchange, considered on its own. -/
theorem five : Case5 := by
  intro s v n base arm
  obtain ⟨t,_,as,_,out,_,_,clear,h,le⟩ := rev_five_labels v n base arm
  exact ⟨as,t,out,le,clear,h⟩

/-- Read the certificate on the numbered one-cycle diagram. A nontrivial
two-colouring rules out every row marked as disconnected. -/
theorem on_cycle (v : Proper s) (cycle : Marked.cycles s = 1) (rep : Bare s (state p))
    (mem : p ∈ Check.sixRows) :
    OnDiagram true p ∧
      ∃ d q, Local.Path p d q ∧ d ≤ 70 ∧ Clear (state q) ∧ Twisted (state q) := by
  obtain ⟨r,ok,g⟩ := guarded_row mem six_table guarded
  cases r with
  | blocked marks =>
    exact False.elim ((show Split p from ⟨marks,g⟩).excludes v rep cycle)
  | arm => contradiction
  | six u ds i j e =>
    simp only [test,sixTest,Bool.and_eq_true,beq_iff_eq] at ok
    obtain ⟨_,⟨⟨⟨start,eq⟩,_⟩,ok⟩⟩ := ok
    cases z : PaperExchange.Entry.plan u ds with
    | none => simp [z] at ok
    | some w =>
      obtain ⟨a,r,out,back,f⟩ := PaperExchange.Entry.plan_sound start z
      refine ⟨⟨u,a,eq,r,out,back,f.imp_left (fun h => ⟨h.1,h.2.1⟩)⟩,?_⟩
      cases l : Local.replay p w with
      | none => simp [z,l] at ok
      | some q =>
        simp only [z,l,Bool.and_eq_true,decide_eq_true_eq] at ok
        obtain ⟨⟨⟨⟨le,cl⟩,sh⟩,ext⟩,same⟩ := ok
        obtain ⟨other,ni,nj⟩ := Check.extra_ok ext
        exact ⟨_,_,Local.replay_path l,le,Check.clear_ok cl,i,j,e,
          Check.shape_ok sh,other,ni,nj,same⟩

theorem six (v : Proper s) (n : s.1.length = 6) (clear : Clear s) (base : Base s)
    (cycle : Marked.cycles s = 1) :
    ∃ as t, Path s as t ∧ as.length ≤ 70 ∧ Clear t ∧ Twisted t := by
  obtain ⟨p,_,len,vp,rep,num⟩ := asRow v
  have b := (Emb.numbered num v).base v base
  have mem := Check.covers6 b (ends vp (len.trans n) (NumberedClear v num clear) b)
  obtain ⟨_,_,_,path,le,c,a⟩ := on_cycle v cycle (Equivalent.symm rep) mem
  exact asPath (goal := Twisted) v vp rep path le c a (fun e w h => h.embed w e)

/-- Use the round trip of §8.2 itself. Its return path establishes
irreducibility at every stage. Only the outward cost is charged here. -/
theorem clear_tails {s : State} (v : Proper s) (b : Base s) :
    ∃ t, Travel (10 * tails s) s t ∧ Proper t ∧ Clear t ∧ Base t := by
  obtain ⟨t,go,_,vt,c,bt⟩ := Promote.clear_round_trip v b
  exact ⟨t,go,vt,c,bt⟩

theorem reach_seven (v : Proper s) (hi : 6 ≤ Marked.mu s) (c : Clear s)
    (split : Marked.seven s ∨ ∃ t, Marked.Projects s t ∧ Proper t ∧ t.1.length = 6 ∧
      Clear t ∧ Base t ∧ Marked.cycles t = 1) :
    ∃ t, Travel 70 s t ∧ Proper t ∧ Marked.seven t := by
  rcases split with ready|⟨t,pr,vt,n,ct,bt,one⟩
  · exact ⟨s,(Travel.refl s).mono (Nat.zero_le _),v,ready⟩
  obtain ⟨_,_,path,le,cl,f⟩ := six vt n ct bt one
  obtain ⟨w,go,vw,dec,vu,lift⟩ := lifted v pr vt path le cl
  have hw := Marked.high (.edge v vw go.cost) hi
  have z := (zero_iff_clear v).mpr c
  have cw : Clear w := (zero_iff_clear vw).mp (by omega)
  exact ⟨w,go,vw,(f.embed vu lift).seven vw hw cw⟩

end Qwe.Rauzy.PaperEntry
