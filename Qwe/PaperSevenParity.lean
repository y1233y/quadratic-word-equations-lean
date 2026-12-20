import Qwe.PaperExchange77
import Qwe.PaperSevenTree0
import Qwe.PaperSevenTree1
import Qwe.Parity

/-! §9.1. Compute the four summands of I on the two specified sets
of pairs. Check four exchanges to the representatives used by the
signed-row argument, including the actual moves on the numbered points.
The four intermediate edges in each case are the edges with indices
4, 3, 2, 1 of the corresponding PaperSevenTree. -/
namespace Qwe.PaperExchange.SevenParity
open Rauzy.Parity

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

abbrev cycle := graph77.c

/-- Pairs in decreasing order of their codes, as in graph77. -/
def original : Bool → Pairs
  | false => [edge 4 9,edge 2 5,edge 1 3]
  | true  => [edge 4 7,edge 2 5,edge 1 3]

def representative : Bool → Pairs
  | false => [edge 8 12,edge 9 11,edge 4 10]
  | true  => [edge 10 12,edge 5 11,edge 4 6]

def row (u : Pairs) : Local.Row :=
  (normalized cycle (extension cycle u)).map fun i =>
    if i < 16 then Int.ofNat i else -Int.ofNat (i-16)

/-- Use the smaller endpoint to order the gaps. The sign records
the direction of traversal and has no effect on the gap number. -/
def attach (f : Nat) (r : Rauzy.Row) (ps : List (Nat × Nat)) : Rauzy.Row :=
  List.zipWith (fun x p =>
    let a := p.2
    let b := atPt f a
    { x with gap := [(.con (min a b),decide (b < a))] }) r ps

def label : Tag
  | [(.con i,_)] => i
  | _ => 0

def labelled (u : Pairs) : Rauzy.State :=
  let s := extension cycle u
  let h := atPt (hi s) (lo s)
  let t := Rauzy.Finite.state (row u)
  (attach cycle.t t.1 (readRow cycle.t (hi (swap s)) 7 h (lo s)),
   attach cycle.b t.2 (readRow cycle.b (hi s) 7 h (lo (hi s))))

/-- In the order of the four terms in Rauzy.Parity.I. -/
def summands (u : Pairs) :=
  let s := labelled u
  (inv (relative (Rauzy.names s.1) (Rauzy.names s.2)),
   inv (tags label s.1), inv (tags label s.2), Negative.d (Rauzy.forget s))

theorem paper_terms :
    summands (original false) = (10,19,15,4) ∧
    summands (original true) = (16,20,9,4) := by decide +kernel

theorem paper_parity (i : Bool) :
    I label label (labelled (original i)) = i.toNat ∧
    parity cycle (extension cycle (original i)) = i.toNat := by
  cases i <;> decide +kernel

theorem rep_row (i : Bool) :
    row (representative i) = Rauzy.Seven.rep i ∧
    I label label (labelled (representative i)) = i.toNat := by
  cases i <;> decide +kernel

private theorem nonsingle {g : Signed.Row} (n : g.length ≠ 1) : label g = 0 := by
  cases g with
  | nil => rfl
  | cons x xs =>
    cases xs
    · exact False.elim (n rfl)
    · cases x.1 <;> simp_all [label]

theorem stable : Stable label := by
  intro g
  by_cases n : g.length = 1
  · obtain ⟨⟨x,b⟩,rfl⟩ := List.length_eq_one_iff.mp n
    cases x <;> rfl
  · rw [nonsingle n,nonsingle (by simpa using n : (Signed.bar g).length ≠ 1)]

theorem matching_labels (i : Bool) :
    Unique label label (labelled (original i)) ∧
    Unique label label (labelled (representative i)) ∧
    Rauzy.blank (labelled (original i)) = Rauzy.Finite.state (row (original i)) ∧
    Rauzy.blank (labelled (representative i)) = Rauzy.Finite.state (Rauzy.Seven.rep i) := by
  unfold Unique
  cases i <;> decide +kernel

theorem forest_classes (i : Bool) :
    graph77.roots = [original false,original true] ∧
    graph77.col (original i) = i.toNat + 1 ∧
    graph77.col (representative i) = i.toNat + 1 := by
  cases i <;> decide +kernel

theorem signed_routes (i : Bool) :
    Rauzy.Seven.Exchange.Route (row (original i)) i := by
  cases i
  · exact Rauzy.Seven.Exchange.tree0_4
  · exact Rauzy.Seven.Exchange.tree1_4

/-- An edge in the five-name exchange graph and moves in both
directions on the full numbered set of fourteen points. -/
structure Step (u v : Pairs) : Prop where
  source : Vertex cycle u
  target : Vertex cycle v
  adj : Adj cycle u v
  go : Path cycle (extension cycle u) (extension cycle v)
  back : Path cycle (extension cycle v) (extension cycle u)
  common_words : ∃ a b,
    replay cycle (extension cycle u) a = extension cycle v ∧ Local.replay (row u) a = some (row v) ∧
    replay cycle (extension cycle v) b = extension cycle u ∧ Local.replay (row v) b = some (row u)

private theorem check {u v : Pairs} (a b : Nat)
    (h : spelled 7 3 256 u = true ∧ spelled 7 3 256 v = true ∧
      extension cycle u ≠ 0 ∧ extension cycle v ≠ 0 ∧
      ((incidences cycle u).any fun x => (incidences cycle v).contains x) = true ∧
      replay cycle (extension cycle u) (Rauzy.Seven.bits 48 a) = extension cycle v ∧
      replay cycle (extension cycle v) (Rauzy.Seven.bits 48 b) = extension cycle u ∧
      Local.replay (row u) (Rauzy.Seven.bits 48 a) = some (row v) ∧
      Local.replay (row v) (Rauzy.Seven.bits 48 b) = some (row u)) :
    Step u v := by
  obtain ⟨x,y,p,q,h,left,right,l,r⟩ := h
  obtain ⟨w,h₁,h₂⟩ := List.any_eq_true.mp h
  exact ⟨⟨spelled_iff.mp x,p⟩,⟨spelled_iff.mp y,q⟩,⟨w,h₁,List.contains_iff_mem.mp h₂⟩,
    replay_sound left q,replay_sound right p,⟨_,_,left,l,right,r⟩⟩

theorem four_steps (i : Bool) :
    ∃ a b d, Step (original i) a ∧ Step a b ∧ Step b d ∧ Step d (representative i) := by
  cases i
  · refine ⟨[edge 6 8,edge 2 5,edge 1 3],
      [edge 9 11,edge 6 8,edge 1 3],
      [edge 8 12,edge 9 11,edge 1 3],?_,?_,?_,?_⟩
    · exact check 6788 199 (by decide +kernel)
    · exact check 313 627 (by decide +kernel)
    · exact check 5171 1282319 (by decide +kernel)
    · exact check 1071 351 (by decide +kernel)
  · refine ⟨[edge 5 8,edge 4 7,edge 1 3],
      [edge 5 8,edge 4 6,edge 1 3],
      [edge 10 12,edge 4 6,edge 1 3],?_,?_,?_,?_⟩
    · exact check 29 17245088 (by decide +kernel)
    · exact check 4789152 4789152 (by decide +kernel)
    · exact check 337678048 29067535 (by decide +kernel)
    · exact check 1071 351 (by decide +kernel)

theorem Step.chain {u v : Pairs} (p : Step u v) : Chain cycle u v :=
  .step p.source p.target p.adj

theorem same_component (i : Bool) :
    Chain cycle (original i) (representative i) ∧
    Path cycle (extension cycle (original i)) (extension cycle (representative i)) ∧
    Path cycle (extension cycle (representative i)) (extension cycle (original i)) := by
  obtain ⟨_,_,_,p,q,r,s⟩ := four_steps i
  exact ⟨p.chain.trans (q.chain.trans (r.chain.trans s.chain)),
    p.go.trans (q.go.trans (r.go.trans s.go)),
    s.back.trans (r.back.trans (q.back.trans p.back))⟩

end Qwe.PaperExchange.SevenParity
