import Qwe.HardSource

/-! # Constructor costs of generating the reduction
Each list step is counted. All loop counters and identifiers are unary.
The three equality tests in a column and construction of the base
identifier for a triple have explicit traversals. Incrementing the
base by five uses five constructors and costs one fixed-size clause.
-/
namespace Qwe.Hard
open Bit Sym

def timesFive : Nat → Nat × Nat
  | 0 => (0,1)
  | n+1 => let p := timesFive n; (p.1+5,p.2+1)

theorem timesFive_eq (n : Nat) : timesFive n = (5*n,n+1) := by
  induction n <;> simp [timesFive,Nat.mul_succ, *]

def makePick (i : Nat) : Test × Nat :=
  let p := timesFive i
  (⟨[var (p.1+3), con 0, var p.1, con 0, var (p.1+1), con 0, var (p.1+2), con 0,
     var (p.1+4)], options⟩,p.2+1)

theorem makePick_eq (i : Nat) : makePick i = (pick i,i+2) := by
  rw [makePick,timesFive_eq]
  rfl

def emitCol (x : Nat) : Nat → List Triple → Word × Nat
  | _,[] => ([],1)
  | b,t::ts =>
    let a₁ := cmp x t.a
    let a₂ := cmp x t.b
    let a₃ := cmp x t.c
    let r := emitCol x (b+5) ts
    (if a₁.1 = .eq then var b :: r.1
     else if a₂.1 = .eq then var (b+1) :: r.1
     else if a₃.1 = .eq then var (b+2) :: r.1
     else r.1,
     1 + a₁.2 + a₂.2 + a₃.2 + r.2)

theorem emitCol_eq (x i : Nat) (ts : List Triple) :
    (emitCol x (5*i) ts).1 = column x i ts := by
  induction ts generalizing i with
  | nil => rfl
  | cons t ts ih =>
    simp only [emitCol,column,incident,(cmp_spec _ _).1,←Nat.mul_succ,ih]
    repeat' first | split | rfl

theorem emitCol_bound (x b : Nat) (ts : List Triple) :
    (emitCol x b ts).2 ≤ ts.length*(3*x+4)+1 := by
  induction ts generalizing b with
  | nil => simp [emitCol]
  | cons t ts ih =>
    have a := (cmp_spec x t.a).2.2
    have c := (cmp_spec x t.b).2.2
    have d := (cmp_spec x t.c).2.2
    specialize ih (b+5)
    rw [emitCol,List.length_cons,Nat.succ_mul]
    dsimp only
    omega

def makeVertex (ts : List Triple) (x : Nat) : Test × Nat :=
  let p := emitCol x 0 ts
  (⟨p.1,[1]⟩,p.2+1)

theorem makeVertex_eq (ts : List Triple) (x : Nat) :
    (makeVertex ts x).1 = checkVertex ts x := by
  have h := emitCol_eq x 0 ts
  simp [makeVertex,h,checkVertex] at *

def generate (g : Nat → Test × Nat) : Nat → Nat → List Test × Nat
  | _,0 => ([],1)
  | i,k+1 =>
    let p := g i
    let r := generate g (i+1) k
    (p.1 :: r.1, p.2+1+r.2)

theorem generated {g : Nat → Test × Nat} {f : Nat → Test} (eq : ∀ x, (g x).1 = f x)
    (n : Nat) : (generate g 0 n).1 = (List.range n).map f := by
  rw [List.range_eq_range']
  generalize (0 : Nat) = i
  induction n generalizing i with
  | zero => rfl
  | succ n ih => simp [generate,List.range'_succ,eq,ih]

theorem generate_bound {g : Nat → Test × Nat} {i n lim : Nat}
    (bound : ∀ x < i+n, (g x).2 ≤ lim) :
    (generate g i n).2 ≤ n*(lim+1)+1 := by
  induction n generalizing i with
  | zero => simp [generate]
  | succ n ih =>
    have a := bound i (by omega)
    have b := ih (i := i+1) (by intro x h; exact bound x (by omega))
    rw [generate,Nat.succ_mul]
    dsimp only
    omega

def buildTests (n : Nat) (ts : List Triple) : List Test × Nat :=
  let m := ts.length
  let p := generate makePick 0 m
  let q := generate (makeVertex ts) 0 n
  (p.1 ++ q.1, (m+1) + p.2 + q.2 + (m+1) + 1)

theorem build_eq (n : Nat) (ts : List Triple) : (buildTests n ts).1 = tests n ts := by
  have a : ∀ x, (makePick x).1 = pick x := by simp [makePick_eq]
  simp [buildTests,generated a,generated (makeVertex_eq ts),tests]

def testsLimit (N : Nat) :=
  (N+1) + (N*((N+2)+1)+1) + (N*((N*(3*N+4)+2)+1)+1) + (N+1) + 1

theorem build_bound (n N : Nat) (ts : List Triple) (a : n ≤ N) (b : ts.length ≤ N) :
    (buildTests n ts).2 ≤ testsLimit N := by
  have u : ∀ x < 0+ts.length, (makePick x).2 ≤ N+2 := by
    intro x lt
    rw [makePick_eq]
    dsimp only
    omega
  have v : ∀ x < 0+n, (makeVertex ts x).2 ≤ N*(3*N+4)+2 := by
    intro x lt
    have lim := emitCol_bound x 0 ts
    have le := Nat.mul_le_mul b (show 3*x+4 ≤ 3*N+4 by omega)
    simp only [makeVertex]
    omega
  have p := generate_bound (i := 0) (n := ts.length) u
  have q := generate_bound (i := 0) (n := n) v
  have s := Nat.mul_le_mul_right ((N+2)+1) b
  have t := Nat.mul_le_mul_right ((N*(3*N+4)+2)+1) a
  simp only [buildTests,testsLimit]
  omega

/-- A single traversal per result symbol in each of the two lists.
Delimiter and target text are fixed for both kinds of test. The cost
includes one dispatch per test and both terminal dispatches. -/
def packTime : List Test → Nat
  | [] => 2
  | t::ts => t.pat.length + t.text.length + 10 + 2 + packTime ts

theorem packTime_eq (ts : List Test) :
    packTime ts = size (pack ts) + 2*ts.length + 2 := by
  rw [pack_size]
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    rw [packTime,total,List.length_cons,ih]
    omega

/-- These two clauses are the implementation of packing. Data constants
are emitted directly with a fixed tag. They are lists of bounded length
in this construction (1 or 13). -/
def emit : List Test → Eqn
  | [] => ([],[])
  | t::ts =>
    let e := emit ts
    (t.pat ++ (sep.map con ++ e.1), t.text.map con ++ (sep.map con ++ e.2))

theorem emit_eq (ts : List Test) : emit ts = pack ts := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    rw [emit,ih]
    simp [pack,together,left]

/-- Writing unary numbers onto an existing output tail takes one
transition per bit, including the terminator. -/
def pushNum : Nat → Stream → Stream
  | 0,s => false::s
  | i+1,s => true::pushNum i s

theorem push_eq (i : Nat) (s : Stream) : pushNum i s = unary i ++ s := by
  induction i <;> simp [pushNum,unary,List.replicate_succ, *]

def writeWord : Word → Stream → Stream
  | [],s => false::s
  | a::u,s => true::tag a::pushNum (ident a) (writeWord u s)

theorem write_eq (w : Word) (s : Stream) : writeWord w s = word w ++ s := by
  induction w <;> simp [writeWord,word,push_eq, *]

def output (e : Eqn) := pushNum 2 (writeWord e.1 (writeWord e.2 []))

theorem output_eq (e : Eqn) : output e = input 2 e := by
  simp [output,push_eq,write_eq,input]

end Qwe.Hard
