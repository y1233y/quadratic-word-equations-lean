import Qwe.OrderedLift
/-! Classify all six-name restrictions without enumerating labeled
exchange classes. An incoming path rules a pattern out. The remaining
patterns obey a fixed weak order in both rows. -/
namespace Qwe.Rauzy.Near
open Select Promote Finite

/-- Relative slots 0,...,6 stand for Z, U, B, V, C, W and a final
common block H. The negative slots include the two distinguished names. -/
def band (s : State) (i j e : Nat) : Nat :=
  if e = i then 2 else if e = j then 4 else
  if Negative.negative (forget s) e then
    if U s e < U s i ∨ V s e < V s i then 2 else 4
  else if U s e < U s i then (if V s e < V s i then 0 else 1)
  else if U s e < U s j then 3 else (if V s e < V s i then 5 else 6)

def lower (l : Nat) := if l = 1 then 5 else if l = 5 then 1 else l

def RegularPair (s : State) (a b x y : Nat) :=
  (Select.Neg s x ↔ a = 2 ∨ a = 4) ∧
  (U s x < U s y → a ≤ b) ∧
  (V s x < V s y → lower a ≤ lower b) ∧
  (a = b → U s x < U s y →
    ((a = 0 ∨ a = 6) → V s x < V s y) ∧ ((a = 2 ∨ a = 4) → V s y < V s x))

instance decPair (s : State) (a b x y : Nat) : Decidable (RegularPair s a b x y) := by
  unfold RegularPair Select.Neg; infer_instance

def Ordered (s : State) := ∀ i j, Shape s i j → ∀ x y, Other s x → Other s y →
  RegularPair s (band s i j x) (band s i j y) x y

def internalNames (s : State) := (names s.1).filter fun z => z != X s && z != Y s

def checkOrder (s : State) :=
  let ns := internalNames s
  ns.all fun i => ns.all fun j => !Check.shape s i j ||
    ns.all fun x => ns.all fun y => decide (RegularPair s (band s i j x) (band s i j y) x y)

theorem checked {s : State} (h : checkOrder s = true) : Ordered s := by
  have mem (e) (m : Other s e) : e ∈ internalNames s := by
    simpa [internalNames,Other,Mem] using m
  intro i j sh x y mx my
  have good : Check.shape s i j = true := by
    simp only [Check.shape,Check.headsOK,Check.internal,Check.ordered,
      Bool.and_eq_true,decide_eq_true_eq]
    exact ⟨⟨⟨⟨sh.first,sh.second⟩,sh.minus,sh.one⟩,sh.minus',sh.two⟩,sh.up,sh.down⟩
  have eq := List.all_eq_true.mp (List.all_eq_true.mp h i (mem _ sh.one.1)) j (mem _ sh.two.1)
  simp only [good,Bool.not_true,Bool.false_or] at eq
  exact of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp eq x (mem _ mx)) y (mem _ my))

inductive Hint where
  | ordered
  | source (q : Local.Row) (bs : List Bool) (i j e : Nat)

def Hint.special : Hint → Bool
  | .ordered => false
  | .source .. => true

def accepts (p : Local.Row) : Hint → Bool
  | .ordered => checkOrder (state p)
  | .source q bs i j e => Local.valid q && Local.irreducible q && bs.length ≤ 12 &&
    Local.replay q bs == some p && activeAt (state q) i j e

def checkList : List Local.Row → List Hint → Bool
  | [],[] => true
  | p::ps,c::cs => accepts p c && checkList ps cs
  | _,_ => false

theorem actual {p : Local.Row} {c : Hint} (ok : accepts p c = true) :
    Forward p ∨ (c.special = false ∧ Ordered (state p)) := by
  cases c with
  | ordered => exact .inr ⟨rfl,checked ok⟩
  | source q bs i j e =>
    simp only [accepts,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at ok
    obtain ⟨⟨⟨⟨v,ir⟩,le⟩,p⟩,a⟩ := ok
    exact .inl ⟨q,bs.length,⟨valid_of_local v,distinct v,irred ir⟩,activeAt_ok a,
      Local.replay_path p,le⟩

theorem extract {ps : List Local.Row} {cs : List Hint} (ok : checkList ps cs = true)
    (p : Local.Row) (mp : p ∈ ps) : ∃ c ∈ cs, accepts p c = true := by
  induction ps generalizing cs with
  | nil => contradiction
  | cons q ps ih =>
    cases cs with
    | nil => contradiction
    | cons c cs =>
      obtain ⟨test,rest⟩ := (Bool.and_eq_true _ _).mp ok
      rcases List.mem_cons.mp mp with rfl|mem
      · exact ⟨_,List.mem_cons_self,test⟩
      · obtain ⟨d,m,h⟩ := ih rest mem
        exact ⟨_,List.mem_cons_of_mem _ m,h⟩
end Qwe.Rauzy.Near
