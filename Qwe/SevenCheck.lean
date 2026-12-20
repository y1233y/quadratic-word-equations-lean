import Qwe.FiveSixMatrix

/-! Reduce seven-letter bases with empty tails to two representatives.
Only the witnesses are supplied externally. The rows are enumerated
by Lean. In each direction a path has at most 36 ordinary moves. -/
namespace Qwe.Rauzy.Seven
open Inversion Finite Promote.Check

def rep : Bool → Local.Row
  | false => [7,-5,-6,-4,3,2,1]
  | true  => [7,-5,-6,4,-3,2,1]

def rows (l : List Nat) :=
  ((signs (l.map Nat.succ)).map fun m => 7 :: (m ++ [1])).filter fun p => hasBase (state p)

def part (i n : Nat) := ((Entry.orders 5).drop i).take n

/-- A path is coded least significant bit first, ending at a sentinel 1. -/
def bits : Nat → Nat → List Bool
  | 0, _ => []
  | k+1, i => if i < 2 then [] else (i % 2 == 1) :: bits k (i/2)

theorem bits_length (k i : Nat) : (bits k i).length ≤ k := by
  induction k generalizing i with
  | zero => exact Nat.le_refl _
  | succ k ih =>
    rw [bits]
    split
    · exact Nat.zero_le _
    · exact Nat.succ_le_succ (ih _)

def Moves (p : Local.Row) : Prop :=
  ∃ b i j, Local.Path p i (rep b) ∧ Local.Path (rep b) j p ∧ i ≤ 36 ∧ j ≤ 36

abbrev Cert := Nat × Nat × Nat

def test (p : Local.Row) (c : Cert) :=
  if c.1 = 2 then
    nonzeroKernel (mat (state p)) (names (state p).1) (fun i => c.2.1.testBit i)
  else
    let q := rep (c.1 == 1)
    (Local.replay p (bits 36 c.2.1) == some q) &&
    (Local.replay q (bits 36 c.2.2) == some p)

def verify : List Local.Row → List Cert → Bool
  | [],[] => true
  | p::ps,c::cs => test p c && verify ps cs
  | _,_ => false

theorem test_ok {p : Local.Row} {c : Cert} (yes : test p c = true)
    (f : Full (mat (state p)) (names (state p).1)) : Moves p := by
  unfold test at yes
  split at yes
  · exact False.elim (singular yes f)
  · simp only [Bool.and_eq_true,beq_iff_eq] at yes
    exact ⟨_,_,_,Local.replay_path yes.1,Local.replay_path yes.2,bits_length ..,bits_length ..⟩

def Outcome (p : Local.Row) := Full (mat (state p)) (names (state p).1) → Moves p

private theorem verified {ps : List Local.Row} {cs : List Cert} (h : verify ps cs = true) :
    ∀ p ∈ ps, Outcome p := by
  induction ps generalizing cs with
  | nil => simp
  | cons p ps ih =>
    cases cs with
    | nil => contradiction
    | cons c cs =>
      obtain ⟨a,b⟩ := (Bool.and_eq_true _ _).mp h
      intro q mq
      rcases List.mem_cons.mp mq with rfl|m
      · exact test_ok a
      · exact ih b q m

def count (i : Nat) (cs : List Cert) := cs.countP fun c => c.1 == i

/-- The three counts distinguish paths to the two representatives
and explicit nonzero kernel vectors. -/
def Checked (ls : List (List Nat)) (a b k : Nat) : Prop :=
  (∀ p ∈ ls.flatMap rows, Outcome p) ∧
  ∃ cs, verify (ls.flatMap rows) cs = true ∧ count 0 cs = a ∧
    count 1 cs = b ∧ count 2 cs = k ∧ cs.length = a + b + k

theorem checked {ls : List (List Nat)} {a b k : Nat} {cs : List Cert}
    (h : verify (ls.flatMap rows) cs = true ∧ count 0 cs = a ∧
      count 1 cs = b ∧ count 2 cs = k ∧ cs.length = a + b + k) : Checked ls a b k :=
  ⟨verified h.1,_,h⟩

private theorem append {ps qs : List Local.Row} {cs ds : List Cert}
    (a : verify ps cs = true) (b : verify qs ds = true) :
    verify (ps ++ qs) (cs ++ ds) = true := by
  induction ps generalizing cs with
  | nil => cases cs <;> first | exact b | contradiction
  | cons p ps ih =>
    cases cs with
    | nil => contradiction
    | cons c cs =>
      obtain ⟨x,y⟩ := (Bool.and_eq_true _ _).mp a
      exact (Bool.and_eq_true _ _).mpr ⟨x,ih y⟩

theorem merge {ls ms : List (List Nat)} {a b c x y z : Nat}
    (u : Checked ls a b c) (v : Checked ms x y z) :
    Checked (ls ++ ms) (a+x) (b+y) (c+z) := by
  obtain ⟨_,cs,h,i,j,k,n⟩ := u
  obtain ⟨_,ds,g,l,m,o,r⟩ := v
  apply checked (cs := cs ++ ds)
  rw [List.flatMap_append]
  refine ⟨append h g,?_,?_,?_,?_⟩
  · exact List.countP_append.trans (by change count 0 cs + count 0 ds = _; rw [i,l])
  · exact List.countP_append.trans (by change count 1 cs + count 1 ds = _; rw [j,m])
  · exact List.countP_append.trans (by change count 2 cs + count 2 ds = _; rw [k,o])
  · rw [List.length_append,n,r]; omega

end Qwe.Rauzy.Seven
