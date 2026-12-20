import Qwe.PaperChordGeneral
import Qwe.PaperChordDirection
import Qwe.PaperDiagramCount
import Qwe.FiveSixRows

/-! §11.1. The one-chord matrix before either tail is cleared.
Read the eight paths of Figure 4 on the normalized five-name inputs.
Only the display and its two visits are checked in coordinates.
Cycle counts and orientations follow from the general rank lemma. -/
namespace Qwe.Rauzy.PaperChord.FiveTour
open Diagram Marked Promote Select Finite
variable {p : Local.Row} {s : State} {i j e : Nat}

private def pinsOf (s : State) := place (X s,false) (Y s,false)
private def topVisit (s : State) (i j e : Nat) : Cell :=
  ⟨e,!seen s.1 i j e,[]⟩
private def botVisit (s : State) (i j e : Nat) : Cell :=
  ⟨e,seen s.2 i j e,[]⟩

/-- Starting at the root the four successive pairs of paths are
(top tail, R), (V,T), (W reversed,S reversed), (U reversed,bottom tail). -/
private def lap (s : State) (i j e : Nat) : Tour.Tour :=
  let m := pinsOf s
  let x := topVisit s i j e
  let y := botVisit s i j e
  [⟨if U s (Y s) < U s e then [x] else [],m (Y s) true,
      if V s e < V s i then [y] else [],m i true⟩,
   ⟨if U s i < U s e ∧ U s e < U s j then [x] else [],m j false,
      if V s j < V s e ∧ V s e < V s (X s) then [y] else [],m (X s) false⟩,
   ⟨if U s j < U s e ∧ U s e < U s (Y s) then [x] else [],m j true,
      if V s i < V s e ∧ V s e < V s j then [y] else [],m i false⟩,
   ⟨if U s e < U s i then [x] else [],m (X s) true,
      if V s (X s) < V s e then [y] else [],none⟩]

private def validLap (s : State) (i j e : Nat) :=
  let m := pinsOf s
  let l := lap s i j e
  let F := Tour.diagram m none l
  let x := topVisit s i j e
  let y := botVisit s i j e
  (initial m none s.1 == initial m none s.2) &&
  (gaps m none s.1).isPerm F.top && (gaps m none s.2).isPerm F.bottom &&
  (Tour.up l).isPerm (Tour.down l) && decide ((Tour.marks l ++ Tour.pins m (Tour.up l)).Nodup) &&
  decide (Tour.word l = [x,y] ∨ Tour.word l = [y,x])

private def reads (s : State) :=
  let ns := names s.1
  ns.any fun i => ns.any fun j => Check.shape s i j &&
    ns.any fun e => Check.extra s i j e && validLap s i j e

set_option maxHeartbeats 25000000 in
set_option maxRecDepth 8192 in
private theorem coordinates : Check.fiveRows.all (fun p => reads (state p)) = true := by
  decide +kernel

private def matrix (x y : Cell) : Chords.Diagram 1 :=
  ⟨fun _ => 0,fun _ => 1,fun _ => x.sign == y.sign,fun _ => by decide,
    fun a b ne => False.elim (ne (Subsingleton.elim _ _))⟩

private theorem two (x y : Cell) : Chart (matrix x y) (fun _ => x.name) [x,y] ↔
    x.name = y.name := by
  constructor
  · intro c
    obtain ⟨_,_,a,b,h,k,_⟩ := c.ends 0
    obtain rfl := Option.some.inj (show some x = _ from a)
    obtain rfl := Option.some.inj (show some y = _ from b)
    exact k.symm
  · intro same
    refine ⟨fun _ _ _ => Subsingleton.elim _ _,fun _ => ⟨x,y,rfl,rfl,rfl,same.symm,rfl⟩,?_⟩
    intro i z h
    have lt := (List.getElem?_eq_some_iff.mp h).choose
    change i < 2 at lt
    exact ⟨0,show i = 0 ∨ i = 1 by omega⟩

private theorem regular (x y : Cell) : (matrix x y).Regular ↔ x.sign = y.sign := by
  have l : List.finRange 1 = [0] := by decide
  constructor
  · intro reg
    by_cases h : x.sign = y.sign
    · exact h
    have ker : (matrix x y).Kernel (fun _ => true) := by
      intro i
      rw [Subsingleton.elim i 0]
      simp [Chords.Diagram.dot,l,Chords.parity,Chords.Diagram.H,matrix,h]
    exact Bool.noConfusion (reg _ ker 0)
  · intro eq z ker i
    rw [Subsingleton.elim i 0]
    simpa [Chords.Diagram.dot,l,Chords.parity,Chords.Diagram.H,matrix,eq] using ker 0

private theorem single_rank {m : Place} {l : Tour.Tour} (v : Proper s)
    (c : Tour.Closed m none l) (d : Displays (Tour.diagram m none l) m s)
    (x y : Cell) (xy : x.name = y.name) (w : Tour.word l = [x,y]) :
    x.sign = y.sign ↔ cycles s = 1 := by
  have chart : Chart (matrix x y) (fun _ => x.name) (Tour.word l) := by
    rw [w]; exact (two ..).mpr xy
  rw [←regular,Seven.count_classes v d c.regular]
  exact (Tour.rank (Tour.presents none m l) c chart).2.1

theorem read_rank (v : Proper s) (ok : validLap s i j e = true) :
    Same s i j e ↔ cycles s = 1 := by
  simp only [validLap,Bool.and_eq_true,beq_iff_eq,List.isPerm_iff,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨⟨meet,top⟩,bot⟩,eq⟩,nd⟩,w⟩ := ok
  have c : Tour.Closed (pinsOf s) none (lap s i j e) := ⟨by simp [lap],rfl,eq,nd⟩
  have d : Displays (Tour.diagram (pinsOf s) none (lap s i j e)) (pinsOf s) s := ⟨meet,top,bot⟩
  have signs : Same s i j e ↔ (topVisit s i j e).sign = (botVisit s i j e).sign := by
    unfold Same topVisit botVisit seen U V Select.Neg Negative.negative forget strip
    grind
  rw [signs]
  rcases w with w|w
  · exact single_rank v c d _ _ rfl w
  · exact eq_comm.trans (single_rank v c d _ _ rfl w)

theorem of_arm (v : Proper s) (n : s.1.length = 5) (b : Base s) (a : ∃ x, Arm s x) :
    ∃ i j e, Shape s i j ∧ Other s e ∧ e ≠ i ∧ e ≠ j ∧ (Same s i j e ↔ cycles s = 1) := by
  obtain ⟨p,rep⟩ := represent v.1
  obtain ⟨f,num⟩ := Numbering.of_bare v.1 rep
  have len : p.length = 5 := by
    have e := Equivalent.length rep
    rw [blank_state,Finite.size] at e
    simpa [blank,n] using e.symm
  have vp : Proper (state p) := ⟨rep.valid v.1,rep.distinct v.2.1,rep.irred v.2.2⟩
  have emb := Emb.numbered num v
  obtain ⟨i,arm⟩ := a
  have mem := Check.covers5 vp len (emb.base v b) ⟨f i,emb.arm v arm⟩
  have test := List.all_eq_true.mp coordinates p mem
  simp only [reads,List.any_eq_true,Bool.and_eq_true] at test
  obtain ⟨i,_,j,_,sh,e,_,o,ok⟩ := test
  obtain ⟨m,ni,nj⟩ := Check.extra_ok o
  have h := Check.shape_ok sh
  obtain ⟨g,rev⟩ := Numbering.of_bare vp.1 (show Bare (state p) s from Equivalent.symm rep)
  have r := Emb.numbered rev vp
  refine ⟨_,_,_,r.shape vp h,r.other m,fun z => ni (r.inj _ _ z),fun z => nj (r.inj _ _ z),?_⟩
  rw [Seven.bare_cycles v vp rep,←read_rank vp ok,Same,Same,r.neg m.1,
    r.u h.one.1.1 m.1,r.u m.1 h.two.1.1,r.v h.one.1.1 m.1,r.v m.1 h.two.1.1]

end Qwe.Rauzy.PaperChord.FiveTour
