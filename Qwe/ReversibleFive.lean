import Qwe.PaperLiteral
import Qwe.PaperFiveLabels
import Qwe.PromoteFinite
import Qwe.ReversibleFiveData

/-! §8.2. Reversible five-name clearance with all ten directed gaps
labelled. Only the literal-name interface requires a separate closing
path for the signed permutation of the variables. -/
namespace Qwe.Rauzy.Promote
open Select Finite

namespace Check

private def testRound (p : Local.Row) (out back : List Bool) (i j : Nat) : Bool :=
  match Local.replay p out with
  | none => false
  | some q => decide (out.length ≤ 10) && decide (back.length ≤ 14) &&
      clear (state q) && shape (state q) i j && Local.replay q back == some p

private def testRounds : List Local.Row → List (List Bool × List Bool × Nat × Nat) → Bool
  | [],[] => true
  | p::ps,(out,back,i,j)::cs => testRound p out back i j && testRounds ps cs
  | _,_ => false

private def Loop (p : Local.Row) : Prop :=
  ∃ q k d, Local.Path p k q ∧ Local.Path q d p ∧ Clear (state q) ∧ Base (state q) ∧
    k ≤ 10 ∧ d ≤ 14

private theorem verify_rounds {ps cs} (ok : testRounds ps cs = true) :
    ∀ p ∈ ps, Loop p := by
  induction ps generalizing cs with
  | nil => simp
  | cons p ps ih =>
    cases cs with
    | nil => contradiction
    | cons c cs =>
      obtain ⟨out,back,i,j⟩ := c
      obtain ⟨first,tail⟩ := (Bool.and_eq_true _ _).mp ok
      intro r hr
      rcases List.mem_cons.mp hr with rfl | mem
      · cases eq : Local.replay r out with
        | none => simp [testRound,eq] at first
        | some q =>
          simp only [testRound,eq,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at first
          obtain ⟨⟨⟨⟨lo,lb⟩,cl⟩,base⟩,ret⟩ := first
          exact ⟨_,_,_,Local.replay_path eq,Local.replay_path ret,clear_ok cl,
            ⟨_,_,shape_ok base⟩,lo,lb⟩
      · exact ih tail _ mem

set_option maxRecDepth 8192 in
set_option maxHeartbeats 32000000 in
private theorem round_data : testRounds fiveRows roundTrips = true := by decide +kernel

/-- The separate short normalized certificates. The labelled exchange
below uses the point table and checks the directed gaps itself. -/
theorem five_round {p : Local.Row} (v : Proper (state p)) (n : p.length = 5)
    (b : Base (state p)) (a : ∃ i, Arm (state p) i) :
    ∃ q k d, Local.Path p k q ∧ Local.Path q d p ∧ Clear (state q) ∧ Base (state q) ∧
      k ≤ 10 ∧ d ≤ 14 :=
  verify_rounds round_data p (covers5 v n b a)

end Check

variable {s : State}

/-- Assign each of the ten distinct tags its actual (possibly empty)
gap, using the correspondence between normalized and original names. -/
private theorem install {r : State} (v : Valid s) (h : Bare r s) :
    ∃ F : GapMap, Equivalent (fill F (tagged r)) s := by
  obtain ⟨f,d,inj,sur,eq⟩ := h
  let F : GapMap := fun i => contents s (2 * f (i/2) + i%2)
  have tag (b : Bool) (x : Cell) :
      paint f d (fillCell F (labelCell b x)) =
        fillCell (contents s) (labelCell b (paint f d (blankCell x))) := by
    have key : F (label b x.name) = contents s (label b (f x.name)) := by
      have p : label b x.name / 2 = x.name := by unfold label; cases b <;> simp <;> omega
      have r : label b x.name % 2 = b.toNat := by unfold label; cases b <;> simp <;> omega
      unfold F
      rw [p,r,label]
    simp [fillCell,paint,blankCell,labelCell,Signed.replaceRow,Signed.replaceToken,key]
  have same : rename f d (fill F (tagged r)) = fill (contents s) (tagged (rename f d (blank r))) := by
    simp only [rename,fill,tagged,blank,List.map_map,Function.comp_def,tag]
  refine ⟨F,f,d,inj,sur,?_⟩
  rw [same,eq,show tagged (blank s) = tagged s by
    simp [tagged,blank,List.map_map,Function.comp_def,labelCell,blankCell],fill_tagged v]

private theorem instantiate {r t u : State} {as bs : List Act} (v : Proper s) (h : Bare r s)
    (out : Path (tagged r) as t) (back : Path t bs u) (returned : Equivalent u (tagged r))
    (c : Clear t) (b : Base t) (cap : as.length ≤ 10) :
    ∃ w z xs ys, Path s xs w ∧ Path w ys z ∧ Equivalent s z ∧
      Clear w ∧ Base w ∧ xs.length ≤ 10 := by
  obtain ⟨F,f,d,inj,sur,e⟩ := install v.1 h
  obtain ⟨xs,go,len⟩ := (out.fill F).transport inj d
  obtain ⟨ys,ret,_⟩ := (back.fill F).transport inj d
  rw [e] at go
  have endEq : Equivalent (fill F u) (fill F (tagged r)) := by
    obtain ⟨g,a,hg,sg,eq⟩ := returned
    refine ⟨g,a,hg,sg,?_⟩
    rw [←eq]
    simp [rename,fill,List.map_map,Function.comp_def,paint,fillCell]
  have left : Equivalent (fill F (tagged r)) s := ⟨f,d,inj,sur,e⟩
  have right (w : State) : Equivalent (fill F w) (rename f d (fill F w)) := ⟨f,d,inj,sur,rfl⟩
  have middle : Bare t (rename f d (fill F t)) := by
    have eq : blank (fill F t) = blank t := by
      simp [blank,fill,List.map_map,Function.comp_def,blankCell,fillCell]
    rw [Bare,←eq]
    exact (right t).bare
  have final := (left.symm.trans endEq.symm).trans (right u)
  have rev : Bare (rename f d (fill F t)) t := Equivalent.symm middle
  have good' : Proper (rename f d (fill F t)) :=
    ⟨go.valid v.1,go.distinct v.2.1,ret.irred (go.valid v.1) (final.irred v.2.2)⟩
  have good : Proper t := ⟨rev.valid good'.1,rev.distinct good'.2.1,rev.irred good'.2.2⟩
  obtain ⟨_,number⟩ := Numbering.of_bare good.1 middle
  have xl : xs.length = as.length := by simpa using congrArg List.length len
  exact ⟨_,_,xs,ys,go,ret,final,NumberedClear good number c,
    (Emb.numbered number good).base good b,by rwa [xl]⟩

/-- Finite check 23(1) with the paper's equality convention. The
backward path already restores every directed gap on the first lap. -/
theorem rev_five_labels (v : Proper s) (n : s.1.length = 5) (b : Base s)
    (a : ∃ i, Arm s i) :
    ∃ w z xs ys, Path s xs w ∧ Path w ys z ∧ Equivalent s z ∧
      Clear w ∧ Base w ∧ xs.length ≤ 10 := by
  obtain ⟨p,rep⟩ := represent v.1
  obtain ⟨f,num⟩ := Numbering.of_bare v.1 rep
  have len : p.length = 5 := by
    have e := Equivalent.length rep
    rw [blank_state,Finite.size] at e
    simpa [blank,n] using e.symm
  have vp : Proper (state p) := ⟨rep.valid v.1,rep.distinct v.2.1,rep.irred v.2.2⟩
  have emb := Emb.numbered num v
  obtain ⟨i,arm⟩ := a
  obtain ⟨_,_,_,_,out,back,eq,c,h,le⟩ := Check.tagged_round vp len
    (emb.base v b) ⟨f i,emb.arm v arm⟩
  exact instantiate v (Equivalent.symm rep) out back eq c h le

/-- Only the stronger literal-name interface needs the order of the
signed permutation of names, after the labelled trip is complete. -/
theorem rev_five_short (v : Proper s) (n : s.1.length = 5) (b : Base s)
    (a : ∃ i, Arm s i) :
    ∃ t as bs, Path s as t ∧ Path t bs s ∧ Clear t ∧ Base t ∧
      as.length ≤ 10 ∧ bs.length ≤ SmallSize.bound 5 := by
  obtain ⟨t,_,as,_,pth,ret,eq,c,base,le⟩ := rev_five_labels v n b a
  obtain ⟨_,close⟩ := Paper.literal_of_equiv (pth.append ret) v.1 eq
  obtain ⟨bs,path,cap⟩ := SmallSize.shorten (pth.valid v.1) (ret.append close)
  rw [←pth.length,n] at cap
  exact ⟨t,as,bs,pth,path,c,base,le,cap⟩

theorem rev_five (v : Proper s) (n : s.1.length = 5) (b : Base s) (a : ∃ i, Arm s i) :
    ∃ t as bs, Path s as t ∧ Path t bs s ∧ Clear t ∧ Base t ∧
      as.length ≤ SmallSize.bound 5 ∧ bs.length ≤ SmallSize.bound 5 := by
  obtain ⟨t,as,bs,p,q,c,h,l,r⟩ := rev_five_short v n b a
  exact ⟨_,_,_,p,q,c,h,Nat.le_trans l (by decide),r⟩

end Qwe.Rauzy.Promote
