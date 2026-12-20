import Qwe.PaperInnerRows
import Qwe.PaperSixGuides

/-! §11.1. Recheck the same exchange paths with the geometric
same-direction test on the output of every forward path. -/
namespace Qwe.Rauzy.PaperChord.Inner
open Promote Promote.Check Select Finite
open Qwe.PaperExchange.Entry
open PaperSix (Guide Lifted)

def test (p : Local.Row) (d : Guide) :=
  let g := PaperSix.Boards.graph d.k
  vertex g d.u && row g.c (PaperExchange.extension g.c d.u) == p &&
    match travel g d.u d.legs with
    | none => false
    | some (v,w) =>
      PaperExchange.clear g.c v && PaperExchange.twisted g.c v &&
      match Local.replay p w with
      | none => false
      | some q =>
        let s := state q
        clear s && shape s d.i d.j && extra s d.i d.j d.e &&
          decide (Same s d.i d.j d.e) &&
          Local.replay q (d.legs.reverse.flatMap Prod.snd) == some p

def table : List Local.Row → List Guide → Bool
  | [],[] => true
  | p::ps,g::gs => test p g && table ps gs
  | _,_ => false

/-- Bound memory by checking small blocks and reassembling both full lists. -/
theorem joinBlocks {ps : List Local.Row} {rs : List Guide} (n : Nat)
    (left : Inner.table (ps.take n) (rs.take n) = true)
    (right : Inner.table (ps.drop n) (rs.drop n) = true) : Inner.table ps rs = true := by
  induction n generalizing ps rs with
  | zero => exact right
  | succ n ih =>
    cases ps <;> cases rs <;> simp only [List.take_succ_cons,List.take_nil,
      List.drop_succ_cons,List.drop_nil,Inner.table,Bool.and_eq_true] at left right ⊢
    · contradiction
    · contradiction
    · exact ⟨left.1,ih left.2 right⟩

def Loop (p : Local.Row) :=
  ∃ q k d, Local.Path p k q ∧ Local.Path q d p ∧ Clear (state q) ∧ Twisted (state q)

theorem verify {p : Local.Row} {d : Guide} (ok : test p d = true) : Lifted p ∧ Loop p := by
  simp only [test,Bool.and_eq_true,beq_iff_eq] at ok
  obtain ⟨⟨start,eq⟩,ok⟩ := ok
  cases z : travel (PaperSix.Boards.graph d.k) d.u d.legs with
  | none => simp [z] at ok
  | some r =>
    obtain ⟨v,w⟩ := r
    obtain ⟨chain,_,_⟩ := travel_sound (PaperSix.Boards.certified d.k) (vertex_ok.mp start) z
    cases h : Local.replay p w with
    | none => simp [z,h] at ok
    | some q =>
      simp only [z,h,Bool.and_eq_true,beq_iff_eq] at ok
      obtain ⟨⟨cv,tw⟩,⟨⟨⟨⟨cl,sh⟩,ext⟩,same⟩,ret⟩⟩ := ok
      obtain ⟨o,ni,nj⟩ := extra_ok ext
      exact ⟨⟨_,_,_,eq,chain,cv,tw⟩,_,_,_,Local.replay_path h,Local.replay_path ret,
        clear_ok cl,d.i,d.j,d.e,shape_ok sh,o,ni,nj,of_decide_eq_true same⟩

theorem verify_all {ps gs} (ok : table ps gs = true) :
    ∀ p ∈ ps, Lifted p ∧ Loop p := by
  induction ps generalizing gs with
  | nil => simp
  | cons p ps ih =>
    cases gs with
    | nil => contradiction
    | cons g gs =>
      obtain ⟨head,tail⟩ := (Bool.and_eq_true _ _).mp ok
      intro p m
      rcases List.mem_cons.mp m with rfl|m
      · exact verify head
      exact ih tail p m

end Qwe.Rauzy.PaperChord.Inner
