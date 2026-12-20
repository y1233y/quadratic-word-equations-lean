import Qwe.PaperEntryCheck
import Qwe.PaperExchange62
import Qwe.PaperExchange63
import Qwe.PaperExchange64
import Qwe.PaperExchange65
import Qwe.ReversibleSixRows

/-! Reversible preparation in §9. On each of the five diagrams use
the same tree of exchanges as Appendix A.2. The trip ends at a cleared
vertex with a same-direction pair. Both winning words are checked also
on the normalized rows. -/
namespace Qwe.Rauzy.PaperSix
open Promote Promote.Check Inversion Select Finite
open Qwe.PaperExchange.Entry
namespace Boards
open PaperExchange
def graph (k : Nat) := match k with
  | 2 => graph62
  | 3 => graph63
  | 4 => graph64
  | 5 => graph65
  | _ => graph66
theorem certified (k : Nat) : (graph k).Certified := by
  unfold graph
  split
  · exact graph62_check.1
  · exact graph63_check.1
  · exact graph64_check.1
  · exact graph65_check.1
  · exact graph66_check.1
end Boards

structure Guide where
  k : Nat
  u : List Nat
  legs : List Leg
  i : Nat
  j : Nat
  e : Nat

def test (p : Local.Row) (d : Guide) :=
  let g := Boards.graph d.k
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
          nonsingular (mat s) [X s,Y s,d.i,d.j,d.e] &&
          Local.replay q (d.legs.reverse.flatMap Prod.snd) == some p

def table : List Local.Row → List Guide → Bool
  | [],[] => true
  | p::ps,g::gs => test p g && table ps gs
  | _,_ => false

/-- Bound memory by checking small blocks and reassembling both full lists. -/
theorem joinBlocks {ps : List Local.Row} {rs : List Guide} (n : Nat)
    (left : table (ps.take n) (rs.take n) = true)
    (right : table (ps.drop n) (rs.drop n) = true) : table ps rs = true := by
  induction n generalizing ps rs with
  | zero => exact right
  | succ n ih =>
    cases ps <;> cases rs <;> simp only [List.take_succ_cons,List.take_nil,
      List.drop_succ_cons,List.drop_nil,table,Bool.and_eq_true] at left right ⊢
    · contradiction
    · contradiction
    · exact ⟨left.1,ih left.2 right⟩

def Loop (p : Local.Row) :=
  ∃ q k d, Local.Path p k q ∧ Local.Path q d p ∧ Clear (state q) ∧ Five (state q)

def Lifted (p : Local.Row) :=
  ∃ k u v, let c := (Boards.graph k).c
           row c (PaperExchange.extension c u) = p ∧ PaperExchange.Chain c u v ∧
             PaperExchange.clear c v = true ∧ PaperExchange.twisted c v = true

theorem verify {p : Local.Row} {d : Guide} (ok : test p d = true) : Lifted p ∧ Loop p := by
  simp only [test,Bool.and_eq_true,beq_iff_eq] at ok
  obtain ⟨⟨start,eq⟩,ok⟩ := ok
  cases z : travel (Boards.graph d.k) d.u d.legs with
  | none => simp [z] at ok
  | some r =>
    obtain ⟨v,w⟩ := r
    obtain ⟨chain,_,_⟩ := travel_sound (Boards.certified d.k) (vertex_ok.mp start) z
    cases h : Local.replay p w with
    | none => simp [z,h] at ok
    | some q =>
      simp only [z,h,Bool.and_eq_true,beq_iff_eq] at ok
      obtain ⟨⟨cv,tw⟩,⟨⟨⟨⟨cl,sh⟩,ext⟩,det⟩,ret⟩⟩ := ok
      obtain ⟨o,ni,nj⟩ := extra_ok ext
      exact ⟨⟨_,_,_,eq,chain,cv,tw⟩,_,_,_,Local.replay_path h,Local.replay_path ret,
        clear_ok cl,d.i,d.j,d.e,shape_ok sh,o,ni,nj,nonsingular_ok det⟩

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

end Qwe.Rauzy.PaperSix
