import Qwe.PaperEntryData
import Qwe.ReplayMoves
import Qwe.EquivalentExpand

/-! Finite check 23(1). Keep ten different directed gap labels on
the five-name diagram. The very words checked on the numbered points
return the labelled rows up to the allowed change of variable names
and reference signs. -/
namespace Qwe.Rauzy.Promote.Check
open Select Finite PaperEntry Near.Replay
open Qwe.PaperExchange.Entry

private def identify (s t : State) (i : Nat) := (names t.1)[(names s.1).idxOf i]?.getD 0
private def reversal (s t : State) (i : Nat) := signAt s.1 i != signAt t.1 (identify s t i)
private def returned (s t : State) :=
  decide (rename (identify s t) (reversal s t) s = t)

private theorem returned_ok {s t : State} (v : Valid s) (w : Valid t)
    (h : returned s t = true) : Equivalent s t := by
  have eq : rename (identify s t) (reversal s t) s = t := of_decide_eq_true h
  have r := Lift.local_equiv v (show Valid (rename (identify s t) (reversal s t) s) by
    rw [eq]; exact w)
  rwa [eq] at r

def labelTest (c : PaperExchange.Board) (e : Nat) (d : Leg) (i j : Nat) : Bool :=
  let s := tagged (state (row c (PaperExchange.extension c [e])))
  match play s d.1 with
  | none => false
  | some t =>
    clear t && shape t ((names t.1)[i-1]?.getD 0) ((names t.1)[j-1]?.getD 0) &&
      match play t d.2 with
      | none => false
      | some u => returned u s

private def labels : Route → Bool
  | .arm k e _ d i j => labelTest (PaperExchange.board 5 k) e d i j
  | _ => false

set_option maxRecDepth 8192 in
set_option maxHeartbeats 32000000 in
theorem five_labels : fiveRoutes.all labels = true := by decide +kernel

private theorem locate {ps : List Local.Row} {rs : List Route} {p : Local.Row}
    (tableOk : table false ps rs = true) (tags : rs.all labels = true) (m : p ∈ ps) :
    ∃ r, test false p r = true ∧ labels r = true := by
  induction ps generalizing rs with
  | nil => contradiction
  | cons x xs ih =>
    cases rs with
    | nil => contradiction
    | cons r rs =>
      obtain ⟨a,b⟩ := (Bool.and_eq_true _ _).mp tableOk
      obtain ⟨c,d⟩ := (Bool.and_eq_true _ _).mp tags
      rcases List.mem_cons.mp m with rfl | h
      · exact ⟨_,a,c⟩
      exact ih b d h

/-- Both paths on the same ten labels, with no repetition of the loop. -/
theorem tagged_round {p : Local.Row} (v : Proper (state p)) (n : p.length = 5)
    (b : Base (state p)) (a : ∃ i, Arm (state p) i) :
    ∃ t u as bs, Path (tagged (state p)) as t ∧ Path t bs u ∧
      Equivalent u (tagged (state p)) ∧ Clear t ∧ Base t ∧ as.length ≤ 10 := by
  obtain ⟨r,ok,tags⟩ := locate five_table five_labels (covers5 v n b a)
  cases r with
  | blocked | six => contradiction
  | arm k e f d i j =>
    simp only [test,armTest,Bool.and_eq_true,beq_iff_eq] at ok
    obtain ⟨_,⟨⟨⟨eq,_⟩,_⟩,a⟩⟩ := ok
    have cap : d.1.length ≤ 10 := by
      split at a
      · contradiction
      · simp only [Bool.and_eq_true,decide_eq_true_eq] at a
        exact a.1.1
    simp only [labels,labelTest,eq] at tags
    cases go : play (tagged (state p)) d.1 with
    | none => simp [go] at tags
    | some t =>
      cases back : play t d.2 with
      | none => simp [go,back] at tags
      | some u =>
        simp only [go,back,Bool.and_eq_true] at tags
        obtain ⟨as,left,l⟩ := path go
        obtain ⟨bs,right,_⟩ := path back
        have w : Valid (tagged (state p)) := by simpa [Valid,tagged] using v.1
        exact ⟨t,u,as,bs,left,right,returned_ok (right.valid (left.valid w)) w tags.2,
          clear_ok tags.1.1,⟨_,_,shape_ok tags.1.2⟩,by rwa [l]⟩

end Qwe.Rauzy.Promote.Check
