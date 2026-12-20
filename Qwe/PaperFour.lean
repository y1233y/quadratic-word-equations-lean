import Qwe.PaperLiteral
import Qwe.PaperJunctionStep
import Qwe.NearClique
import Qwe.ActiveDefs

/-! Proposition 25, §8.4. A literal round trip on arbitrary directed
gaps, with at most n innermost-chord exchanges after tail clearance. -/
namespace Qwe.Rauzy.PaperChord
open Select Promote Near Marked

def TwoNegative (s : State) :=
  Negative.d (forget s) = 2 ∧ ¬ Select.Neg s (X s) ∧ ¬ Select.Neg s (Y s) ∧
    Irred (restrictTo (posName s) s)

private theorem last_irred {l r : Row} {x y : Cell} (nd : (names (l ++ [x])).Nodup)
    (same : x.name = y.name) : Irred (l ++ [x],y::r) := by
  intro k hk cap perm
  have here : x.name ∈ (names (l ++ [x])).take k := by
    apply perm.mem_iff.mpr
    rw [same]
    cases k
    · contradiction
    · exact List.mem_cons_self
  have le : k ≤ (names l).length := by simp [names] at cap ⊢; omega
  rw [show names (l ++ [x]) = names l ++ [x.name] from List.map_append] at here nd
  rw [List.take_append_of_le_length le] at here
  exact (List.nodup_append.mp nd).2.2 _ (List.mem_of_mem_take here) _ List.mem_cons_self rfl

private theorem positive_projection {s : State} (c : Cleared s) :
    Irred (restrictTo (posName s) s) := by
  have d : posName s (Y s) = true := by
    obtain ⟨_,_,h⟩ := c.base
    simp [posName,show Negative.negative (forget s) (Y s) = false from Bool.eq_false_iff.mpr h.second]
  have nd : (names (restrictTo (posName s) s).1).Nodup := by
    have le := (List.filter_sublist (l := s.1) (p := fun x => posName s x.name)).map Cell.name
    exact c.ok.1.1.sublist le
  obtain ⟨x,y,l,r,g,h,rfl⟩ := c.aligned
  generalize eq : posName _ = p at d nd ⊢
  change p y.name = true at d
  let L := (x::l).filter (fun z => p z.name)
  let R := (r ++ [(⟨x.name,x.sign,h⟩ : Cell)]).filter (fun z : Cell => p z.name)
  have e : restrictTo p (x :: (l ++ [⟨y.name,y.sign,g⟩]),
        y :: (r ++ [⟨x.name,x.sign,h⟩])) = (L ++ [⟨y.name,y.sign,g⟩], y::R) := by
    unfold restrictTo L R
    rw [← List.cons_append,List.filter_append]
    simp [d]
  rw [e] at nd ⊢
  exact last_irred nd rfl

private theorem finish (P : Board) (v : Proper P.state) (cl : Clear P.state)
    (p : Shape P.state P.B.name P.C.name)
    (no : ∀ z ∈ P.extra, ¬Select.Neg P.state z) : TwoNegative P.state := by
  refine ⟨?_,p.first,p.second,positive_projection ⟨v,cl,_,_,p⟩⟩
  let neg := Negative.negative (forget P.state)
  change (names P.state.1).countP neg = 2
  rw [P.top_perm.countP_eq neg,List.countP_append]
  have none : P.extra.countP neg = 0 := by
    rw [List.countP_eq_zero]
    exact no
  have ha : neg P.A.name = false := Bool.eq_false_iff.mpr p.first
  have hd : neg P.D.name = false := Bool.eq_false_iff.mpr p.second
  have hb : neg P.B.name = true := p.minus
  have hc : neg P.C.name = true := p.minus'
  simp [none,Board.base,ha,hb,hc,hd]

def Outcome (s : State) := seven s ∨ (Cleared s ∧ TwoNegative s)

def Visit (n : Nat) (s : State) :=
  ∃ t as bs, Path s as t ∧ Path t bs s ∧ Proper t ∧ Outcome t ∧
    runs as ≤ n ∧ runs bs ≤ n

namespace Junction

private theorem stop {n : Nat} {s : State} (v : Proper s) (o : Outcome s) : Visit n s :=
  ⟨s,[],[],.nil _,.nil _,v,o,Nat.zero_le _,Nat.zero_le _⟩

theorem solve (P : Board) (v : Proper P.state) (hi : 6 ≤ mu P.state) :
    Visit (60 * mass P + SmallSize.bound 6) P.state := by
  by_cases mark : seven P.state
  · exact stop v (.inl mark)
  by_cases trip : Innermost.ToSeven P.state
  · obtain ⟨_,_,_,a,b,w,seven,la,lb⟩ := trip
    exact ⟨_,_,_,a,b,w,.inl seven,by omega,by omega⟩
  obtain ⟨cl,p⟩ := visible P v
  by_cases bad : ∃ z ∈ P.extra, Select.Neg P.state z
  · obtain ⟨z,hz,neg⟩ := bad
    have apart : z ∉ P.base := fun m => (P.partition v.1).2.2.1 z m hz
    simp only [Board.base,List.mem_cons,List.not_mem_nil,or_false,not_or] at apart
    have mz : Innermost.Minus P.state z :=
      ⟨⟨P.top_perm.mem_iff.mpr (List.mem_append_right _ hz),apart.1,apart.2.2.2⟩,neg⟩
    obtain ⟨x,mx,a,b,adj⟩ := Innermost.choose ⟨v,hi,mark,trip,cl,_,_,p⟩ p mz apart.2.1 apart.2.2.1
    obtain ⟨L,⟨_,_,go,back,lo,lb⟩,lt⟩ := step v.1 mx a b adj
    have w : Proper L.state :=
      ⟨go.valid v.1,go.distinct v.2.1,back.irred (go.valid v.1) v.2.2⟩
    obtain ⟨t,_,_,out,ret,vt,h,first,last⟩ := solve L w (high (.edge v w (Cost.of_path go)) hi)
    refine ⟨t,_,_,go.append out,ret.append back,vt,h,?_,?_⟩ <;>
      apply Nat.le_trans (runs_append_le _ _) <;> omega
  exact stop v (.inr ⟨⟨v,cl,_,_,p⟩,finish P v cl p (fun z m h => bad ⟨z,m,h⟩)⟩)
termination_by mass P
decreasing_by exact lt

end Junction

def fourCost := SmallSize.bound 4 + SmallSize.bound 5 * 2 + 60 + SmallSize.bound 6

/-- Every move is lifted on the original names. The final endpoint
of the return is exactly the starting pair, including all gaps. -/
theorem proposition25 {s : State} (v : Proper s) (hi : 6 ≤ mu s) (h : four s) :
    Visit (fourCost * s.1.length) s := by
  obtain ⟨w,d,_,_,p,out,back,irr,ro,rb⟩ := Paper.lift_visit h v.1 v.2.2
  have vw : Valid w := p.valid P_proper.1
  have vu : Proper (expandState d w) := ⟨out.valid v.1,out.distinct v.2.1,irr⟩
  have seen : VisibleP P := ⟨fun _ => true,⟨_,_,rfl,rfl⟩,⟨_,_,rfl,rfl⟩,Equivalent.refl _⟩
  have start := base_of_visible vu ((seen.bare p).expand vw vu.1)
  obtain ⟨t,_,_,go,ret,vt,cl,⟨i,j,sh⟩,lg,lr⟩ := clear_both vu start
  obtain ⟨L,rfl,_,_⟩ := decompose vt cl sh
  have hl := high (.edge v vt (Cost.of_path (out.append go))) hi
  obtain ⟨u,_,_,a,b,vu',o,ca,cb⟩ := Junction.solve L vt hl
  have cap : SmallSize.bound 5 * tails (expandState d w) ≤ SmallSize.bound 5 * 2 * s.1.length := by
    rw [out.length,Nat.mul_assoc]; exact Nat.mul_le_mul_left _ (tails_bound vu)
  have size : SmallSize.bound 4 ≤ SmallSize.bound 4 * s.1.length :=
    Nat.le_mul_of_pos_right _ (positive v)
  have six : SmallSize.bound 6 ≤ SmallSize.bound 6 * s.1.length :=
    Nat.le_mul_of_pos_right _ (positive v)
  have lim := Junction.limit L
  have len := (out.append go).length
  refine ⟨u,_,_,(out.append go).append a,(b.append ret).append back,vu',o,?_,?_⟩
  · apply Nat.le_trans (runs_append_le _ _)
    rw [fourCost,Nat.add_mul,Nat.add_mul,Nat.add_mul]
    exact Nat.le_trans (Nat.add_le_add (runs_append_le _ _) (Nat.le_refl _)) (by omega)
  · apply Nat.le_trans (runs_append_le _ _)
    rw [fourCost,Nat.add_mul,Nat.add_mul,Nat.add_mul]
    exact Nat.le_trans (Nat.add_le_add (runs_append_le _ _) (Nat.le_refl _)) (by omega)

end Qwe.Rauzy.PaperChord
