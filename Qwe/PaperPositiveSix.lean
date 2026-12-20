import Qwe.EntryBase
import Qwe.PositivePattern

/-! Appendix B.9, Finite check 42(1). The top order is A,...,F,
encoded by 0,...,5. A row specifies the normalized bottom order.
For each row the certificate gives a path from FCBEDA and the
two successor indices. These are checked in small independent batches.
The seven-row test uses the same Pattern.Six as the general proof. -/
namespace Qwe.Rauzy.Plain.PositiveSix

set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

def start : Row := [5,2,1,4,3,0]

/-- The top head 0 wins. The first bottom name moves just before 0. -/
private def moveBefore (y : Nat) : Row → Row
  | [] => [y]
  | 0::r => y::0::r
  | x::r => x::moveBefore y r

def top : Row → Row
  | [] => []
  | x::r => moveBefore x r

/-- The bottom head y wins. Moving 0 immediately before y upstairs
sends its position to y-1 and shifts positions 1,...,y-1 down by one.
Renormalize by applying this position map to the bottom row. -/
def bottom (p : Row) : Row :=
  let y := p.headD 0
  p.map fun x => if x = 0 then y-1 else if x < y then x-1 else x

def nextRow (p : Row) (b : Bool) : Row := if b then bottom p else top p

inductive InA : Row → Prop where
  | first : InA start
  | step {p : Row} (h : InA p) (b : Bool) : InA (nextRow p b)

private def replay (p : Row) : List Bool → Row
  | [] => p
  | b::bs => replay (nextRow p b) bs

private theorem replay_mem {p : Row} (h : InA p) (bs : List Bool) :
    InA (replay p bs) := by
  induction bs generalizing p with
  | nil => exact h
  | cons b bs ih => exact ih (.step h b)

private abbrev Cert := Row × List Bool × Nat × Nat

private def part0 : List Cert := [
  ([1,3,2,5,0,4],[true,true,true,true,false,true,false,false,true,false],57,0),
  ([1,3,2,5,4,0],[false,false,false,false,true,false,true,true,false,false],58,1),
  ([1,3,5,0,2,4],[false,false,false,false,true,true,false,true,true,false],62,2),
  ([1,3,5,0,4,2],[false,false,false,false,true,false,false],63,3),
  ([1,3,5,2,0,4],[true,true,true,false,true,false,true,false,false,false,true,false,false],65,4),
  ([1,3,5,2,4,0],[true,true,true,false,true,true,false],67,5),
  ([1,3,5,4,0,2],[false,false,false,false,true,true,false,true,true,true,true,false,false],69,6),
  ([1,3,5,4,2,0],[false,false,false,true,false,true,false,true,true,true,false,false,false],70,7),
  ([1,4,0,2,5,3],[false,false,false,true,false,true,false,true,true,true,false,true,false],78,8),
  ([1,4,2,5,0,3],[false,false,false,true,false,false,false],90,9),
  ([1,4,2,5,3,0],[true,true,true,true,false,false,true,false,false,false],91,10),
  ([1,4,3,0,5,2],[false,false,false,false,true,false,true,true,false,true,true,false,false],92,11)]

private def part1 : List Cert := [
  ([1,4,3,5,0,2],[false,false,false,true,false,true,false,true,false],97,12),
  ([1,4,3,5,2,0],[false,false],98,13),
  ([1,5,0,2,4,3],[true,true,true,false,true,false,true,false,false,false,true,true,false],106,14),
  ([1,5,0,3,2,4],[true,false],107,15),
  ([1,5,2,4,0,3],[false,false,false,false,true,false,true,true,true,true,false,false,false],117,16),
  ([1,5,2,4,3,0],[true,true,true,true,false,true,false],119,17),
  ([1,5,3,0,2,4],[false,false,false,true,false,true,false,true,true,true,true,false,false],123,18),
  ([1,5,3,2,4,0],[true,true,true,false,true,false,true,false,false],126,19),
  ([1,5,4,0,3,2],[false,false,false,true,true,false],127,20),
  ([1,5,4,3,0,2],[true,true,true,false,false,false],133,21),
  ([2,0,3,5,1,4],[true,true,true,false,true,false,true,false,false,false,true,false,true],22,25),
  ([2,0,3,5,4,1],[false,false,false,true,false,true,false,true,true,true,false,false,true],23,26)]

private def part2 : List Cert := [
  ([2,0,4,3,5,1],[false,true],24,27),
  ([2,1,3,5,0,4],[true,true,true,false,true,false,true,false,false,false,true,false],4,22),
  ([2,1,3,5,4,0],[false,false,false,true,false,true,false,true,true,true,false,false],7,23),
  ([2,1,4,3,5,0],[false],13,24),
  ([2,4,0,3,5,1],[false,false,false,false,true,true,false,true,false,true],85,31),
  ([2,4,0,5,1,3],[false,false,false,false,true,false,true,true,true,true,false,true],86,32),
  ([2,4,0,5,3,1],[true,true,true,false,true,false],87,33),
  ([2,4,1,3,5,0],[false,false,false,false,true,true,false,true,false],81,28),
  ([2,4,1,5,0,3],[false,false,false,false,true,false,true,true,true,true,false],83,29),
  ([2,4,1,5,3,0],[true,true,true,false,true,false,true],84,30),
  ([2,4,3,0,5,1],[true,true,true,true,false,true,false,false,false,true],95,35),
  ([2,4,3,1,5,0],[true,true,true,true,false,true,false,false,false],94,34)]

private def part3 : List Cert := [
  ([2,5,0,3,1,4],[true,true,true,true,false,false,true,false,true,false],113,38),
  ([2,5,0,4,1,3],[false,false,false,true,false,true],114,39),
  ([2,5,1,3,0,4],[true,true,true,true,false,false,true,false,true,false,true],110,36),
  ([2,5,1,4,0,3],[false,false,false,true,false],111,37),
  ([2,5,3,0,4,1],[true,true,true,true,false,false],125,41),
  ([2,5,3,1,4,0],[true,true,true,true,false,false,true],124,40),
  ([2,5,4,0,3,1],[true,true,true,false,false,true,true,false,true],130,43),
  ([2,5,4,1,3,0],[true,true,true,false,false,true,true,false],129,42),
  ([3,0,4,1,5,2],[true,true,true,true,false,false,true,false,false,true],44,54),
  ([3,0,4,2,5,1],[false,false,false,false,true,false,true,true,false,true,true,false,true],45,55),
  ([3,0,5,1,4,2],[true,true,true,true,false,true,true],46,56),
  ([3,0,5,2,1,4],[false,false,false,true,false,true,false,true,true,true,true,false,true],47,57)]

private def part4 : List Cert := [
  ([3,0,5,4,2,1],[true,true,true,false,false,true],48,58),
  ([3,1,4,0,5,2],[false,false,false,false,true,false,true,true,false,true,true,false],11,45),
  ([3,1,4,2,5,0],[true,true,true,true,false,false,true,false,false],10,44),
  ([3,1,5,0,2,4],[false,false,false,true,false,true,false,true,true,true,true,false],18,47),
  ([3,1,5,2,4,0],[true,true,true,true,false,true],17,46),
  ([3,1,5,4,0,2],[true,true,true,false,false],21,48),
  ([3,2,4,0,5,1],[true,true,true,true,false,false,true,false,false,true,true],34,50),
  ([3,2,4,1,5,0],[true,true,true,false,true,false,true,false,false,false,false],33,49),
  ([3,2,5,0,4,1],[true,true,true,true,false],40,52),
  ([3,2,5,1,0,4],[true,true,true,true,false,true,false,false,true,false,false],38,51),
  ([3,2,5,4,1,0],[true,true,true,false,false,true,true],43,53),
  ([3,5,0,2,1,4],[false,false,false,false,true,false,true,true,true,false],120,65)]

private def part5 : List Cert := [
  ([3,5,0,2,4,1],[false,false,false,false,true,true],121,66),
  ([3,5,0,4,2,1],[false,false,false,true,true,false,false,true,false],122,67),
  ([3,5,1,0,2,4],[false,false,false,false,true,true,false,true,true,false,false],108,59),
  ([3,5,1,0,4,2],[false,false,false,false,true],109,60),
  ([3,5,1,4,0,2],[true,true,true,false,true,true,false,false,true],112,61),
  ([3,5,2,1,0,4],[false,false,false,false,true,false,true,true,true,false,true],115,62),
  ([3,5,2,1,4,0],[false,false,false,false],116,63),
  ([3,5,2,4,1,0],[true,true,true,false,true,true,false,false],118,64),
  ([3,5,4,0,2,1],[false,false,false,false,true,false,true,true,true,true,false,false,true,true,false],132,70),
  ([3,5,4,1,0,2],[false,false,false,false,true,true,false,true,true,true,true,false,false,false],128,68),
  ([3,5,4,2,1,0],[false,false,false,true,false,true,false,true,true,true,false,false,false,false],131,69),
  ([4,0,2,1,5,3],[false,false,false,false,true,false,true,true,false,true],71,92)]

private def part6 : List Cert := [
  ([4,0,2,5,1,3],[true,true,true,false,true,true,true],72,93),
  ([4,0,2,5,3,1],[false,false,false,false,true,true,false,true,true,true,true,false,true],73,94),
  ([4,0,3,1,5,2],[false,false,false,true,false,true,false,true,true,true,false,true,true],74,95),
  ([4,0,5,1,3,2],[false,false,false,false,true,false,true,true,true,true,false,false,true],75,96),
  ([4,0,5,2,1,3],[true,true,true,false,true,false,true,false,true],76,97),
  ([4,0,5,3,2,1],[false,false,false,true,true,true],77,98),
  ([4,1,0,2,5,3],[false,false,false,true,false,true,false,true,true,true,false,true],8,74),
  ([4,1,3,2,5,0],[false,false,false,false,true,false,true,true,false],1,71),
  ([4,1,3,5,0,2],[false,false,false,false,true,true,false,true,true,true,true,false],6,73),
  ([4,1,3,5,2,0],[true,true,true,false,true,true],5,72),
  ([4,1,5,0,3,2],[false,false,false,true,true],20,77),
  ([4,1,5,2,0,3],[false,false,false,false,true,false,true,true,true,true,false,false],16,75)]

private def part7 : List Cert := [
  ([4,1,5,3,2,0],[true,true,true,false,true,false,true,false],19,76),
  ([4,2,0,3,5,1],[false,false,false,false,true,true,false,true,false,true,false],28,79),
  ([4,2,0,5,1,3],[true,true,true,true,false,true,false,false,false,false,true],29,80),
  ([4,2,0,5,3,1],[true,true,true,false,true],30,81),
  ([4,2,1,3,5,0],[false,false,false,true,false,true,false,true,true,true,false],26,78),
  ([4,2,5,0,3,1],[false,false,false,true,false,false,true,true,false],42,84),
  ([4,2,5,1,0,3],[false,false,false,true],39,82),
  ([4,2,5,3,1,0],[true,true,true,true,false,false,true,false,false,false,false],41,83),
  ([4,3,1,0,5,2],[false,false,false,false,true,false,true,true,false,true,true],49,85),
  ([4,3,1,5,0,2],[true,true,true,false],53,87),
  ([4,3,1,5,2,0],[true,true,true,true,false,true,false,false,false,false],52,86),
  ([4,3,2,0,5,1],[true,true,true,true,false,true,false,false,false,true,false],54,88)]

private def part8 : List Cert := [
  ([4,3,5,0,2,1],[false,false,false,false,true,false,true,true,true,true,false,false,true,true],68,91),
  ([4,3,5,1,0,2],[false,false,false,true,false,true,false,true,false,false],64,89),
  ([4,3,5,2,1,0],[false,false,false],66,90),
  ([5,0,2,1,4,3],[true,true,true,true,false,true,false,false,true,true],99,127),
  ([5,0,2,4,1,3],[false,false,false,false,true,true,false,true,true,true],100,128),
  ([5,0,2,4,3,1],[false,false,false,false,true,false,true],101,129),
  ([5,0,3,1,4,2],[false,false,false,true,false,false,true],102,130),
  ([5,0,3,2,4,1],[false,false,false,true,false,true,false,true,true],103,131),
  ([5,0,4,1,3,2],[true,true,true,false,true,false,true,false,false,false,true,true,true],104,132),
  ([5,0,4,2,1,3],[true,true],105,133),
  ([5,1,0,2,4,3],[true,true,true,false,true,false,true,false,false,false,true,true],14,104),
  ([5,1,0,3,2,4],[true],15,105)]

private def part9 : List Cert := [
  ([5,1,3,0,2,4],[false,false,false,false,true,true,false,true,true],2,100),
  ([5,1,3,0,4,2],[false,false,false,false,true,false],3,101),
  ([5,1,3,2,0,4],[true,true,true,true,false,true,false,false,true],0,99),
  ([5,1,4,2,0,3],[false,false,false,true,false,false],9,102),
  ([5,1,4,3,0,2],[false,false,false,true,false,true,false,true],12,103),
  ([5,2,0,3,1,4],[true,true,true,true,false,false,true,false,true],36,111),
  ([5,2,0,4,1,3],[false,false,false,true,false,true,false],37,112),
  ([5,2,1,3,0,4],[true,true,true,false,true,false,true,false,false,false,true],25,106),
  ([5,2,1,4,3,0],[],27,107),
  ([5,2,4,1,0,3],[false,false,false,false,true,false,true,true,true,true],32,109),
  ([5,2,4,1,3,0],[false,false,false,false,true,true,false,true],31,108),
  ([5,2,4,3,1,0],[true,true,true,true,false,true,false,false],35,110)]

private def part10 : List Cert := [
  ([5,3,0,2,1,4],[false,false,false,false,true,false,true,true,true],59,117),
  ([5,3,0,2,4,1],[false,false,false,false,true,true,false],60,118),
  ([5,3,0,4,2,1],[false,false,false,true,true,false,false,true],61,119),
  ([5,3,1,0,2,4],[false,false,false,true,false,true,false,true,true,true,true],51,114),
  ([5,3,1,4,2,0],[true,true,true,true,false,false,true,false],50,113),
  ([5,3,2,0,4,1],[true,true,true,true],56,116),
  ([5,3,2,4,1,0],[true,true,true,false,true,false,true,false,false,false],55,115),
  ([5,4,1,0,3,2],[false,false,false,true,true,false,false],82,122),
  ([5,4,1,3,0,2],[false,false,false,false,true,true,false,true,true,true,true],80,121),
  ([5,4,1,3,2,0],[false,false,false,false,true,false,true,true],79,120),
  ([5,4,2,0,3,1],[false,false,false,true,false,false,true,true],89,124),
  ([5,4,2,1,3,0],[false,false,false,true,false,true,false,true,true,true],88,123)]

private def part11 : List Cert := [
  ([5,4,3,0,2,1],[true,true,true,false,true,false,true,false,false,false,true,true,true,true],96,126),
  ([5,4,3,1,0,2],[true,true,true],93,125)]

private def cert : List Cert :=
  part0 ++ part1 ++ part2 ++ part3 ++
  part4 ++ part5 ++ part6 ++ part7 ++
  part8 ++ part9 ++ part10 ++ part11

def rows : List Row := cert.map Prod.fst

private def check (c : Cert) : Bool :=
  (replay start c.2.1 == c.1) &&
  ((rows[c.2.2.1]? == some (top c.1)) &&
    (rows[c.2.2.2]? == some (bottom c.1)))

private theorem ok0 : part0.all check = true := by decide +kernel
private theorem ok1 : part1.all check = true := by decide +kernel
private theorem ok2 : part2.all check = true := by decide +kernel
private theorem ok3 : part3.all check = true := by decide +kernel
private theorem ok4 : part4.all check = true := by decide +kernel
private theorem ok5 : part5.all check = true := by decide +kernel
private theorem ok6 : part6.all check = true := by decide +kernel
private theorem ok7 : part7.all check = true := by decide +kernel
private theorem ok8 : part8.all check = true := by decide +kernel
private theorem ok9 : part9.all check = true := by decide +kernel
private theorem ok10 : part10.all check = true := by decide +kernel
private theorem ok11 : part11.all check = true := by decide +kernel

private theorem complete : cert.all check = true := by
  simp only [cert,List.all_append,
    ok0,ok1,ok2,ok3,ok4,ok5,
    ok6,ok7,ok8,ok9,ok10,ok11,Bool.and_true]

private theorem certificate {p : Row} (h : p ∈ rows) :
    InA p ∧ top p ∈ rows ∧ bottom p ∈ rows := by
  obtain ⟨c,mc,rfl⟩ := List.mem_map.mp h
  have ok := List.all_eq_true.mp complete c mc
  simp only [check,Bool.and_eq_true,beq_iff_eq] at ok
  exact ⟨ok.1 ▸ replay_mem .first c.2.1,
    List.mem_of_getElem? ok.2.1,List.mem_of_getElem? ok.2.2⟩

/-- Coverage follows by induction on moves. Each listed state is
reachable by the independently replayed path in its certificate. -/
theorem inA_iff {p : Row} : InA p ↔ p ∈ rows := by
  refine ⟨fun h => ?_,fun h => (certificate h).1⟩
  induction h with
  | first => decide +kernel
  | step _ b ih =>
    cases b
    · exact (certificate ih).2.1
    · exact (certificate ih).2.2

private def code (p : Row) := p.foldl (fun n x => 8*n + x) 1

private def increasing : Nat → List Row → Bool
  | _,[] => true
  | n,p::ps => decide (n < code p) && increasing (code p) ps

private theorem distinct {ps : List Row} {n : Nat} (a : increasing n ps = true) :
    ps.Nodup ∧ ∀ p ∈ ps, n < code p := by
  induction ps generalizing n with
  | nil => simp
  | cons p ps ih =>
    rw [increasing,Bool.and_eq_true,decide_eq_true_eq] at a
    obtain ⟨nd,hi⟩ := ih a.2
    refine ⟨List.nodup_cons.mpr ⟨fun h => Nat.lt_irrefl _ (hi p h),nd⟩,?_⟩
    intro q h
    rcases List.mem_cons.mp h with rfl|m
    · exact a.1
    · exact Nat.lt_trans a.1 (hi q m)

theorem class_size : rows.length = 134 ∧ rows.Nodup :=
  ⟨by decide +kernel,(distinct (n := 0) (ps := rows) (by decide +kernel)).1⟩

def middle : Row := [1,2,3,4]
def standard (v : Row) : Row := 5 :: (v ++ [0])

private def same (v : Row) (x y : Nat) :=
  decide (middle.idxOf x < middle.idxOf y ↔ v.idxOf x < v.idxOf y)

def test (v : Row) : Bool :=
  middle.any fun x =>
    (middle.any fun w => !(same v x w)) &&
    (middle.any fun y => middle.any fun z =>
      same v x y && (same v x z && !(same v y z)))

theorem test_iff (v : Row) : test v = true ↔ Pattern.Six middle v := by
  simp [test,same,Pattern.Six,Pattern.Busy,Pattern.Same,List.any_eq_true]

/-- The order is the insertion order of Entry.orders, starting at 1. -/
def passing : List Row := [
  [5,3,2,4,1,0], -- FDCEBA
  [5,2,4,3,1,0], -- FCEDBA
  [5,4,2,1,3,0], -- FECBDA
  [5,2,4,1,3,0], -- FCEBDA
  [5,2,1,4,3,0], -- FCBEDA
  [5,3,1,4,2,0], -- FDBECA
  [5,4,1,3,2,0]] -- FEBDCA

theorem seven :
    (Entry.orders 4).length = 24 ∧
    ((Entry.orders 4).filter test).map standard = passing ∧
    passing.length = 7 ∧ passing.all (fun p => rows.contains p) = true := by
  decide +kernel

theorem reverse_excluded : ¬InA [5,4,3,2,1,0] := by
  rw [inA_iff]
  decide +kernel

theorem finiteCheck42_1 {v : Row} (perm : v.Perm middle) (h : Pattern.Six middle v) :
    InA (standard v) ∧ ¬InA [5,4,3,2,1,0] := by
  have m : v ∈ Entry.orders 4 := Entry.included_order (n := 4) (by
    rw [show Local.indices 4 = middle by decide +kernel]
    exact perm)
  have hit : standard v ∈ passing := by
    rw [←seven.2.1]
    exact List.mem_map_of_mem (List.mem_filter.mpr ⟨m,(test_iff v).mpr h⟩)
  have yes := List.all_eq_true.mp seven.2.2.2 (standard v) hit
  exact ⟨inA_iff.mpr (List.contains_iff_mem.mp yes),reverse_excluded⟩

end Qwe.Rauzy.Plain.PositiveSix
