import Qwe.PaperHardness

/-!
Deterministic first-order constructor programs, with sharing. A register
contains a pointer to a constructor cell. A fixed finite expression can
inspect, build or select cells, bind the result of a call, and branch.
Each procedure activation costs one unit plus the costs of all calls in
the chosen branch. Inlining a fixed expression costs a program-dependent
constant. No primitive inspects a time annotation.

The indices give the input-output function and a time budget. The only
rule introducing a recursive procedure checks its equation on *every*
input and charges strictly more than the sum of the subcall budgets.
Induction on the budget therefore justifies every recursive call.
-/
namespace Qwe.Bit.Model


/-- Constructor instructions on pointers. In particular there is no
primitive equality test on lists or on unbounded naturals. -/
inductive Op : {A B : Type} → (A → B) → Prop
  | first {A B : Type} : Op (@Prod.fst A B)
  | second {A B : Type} : Op (@Prod.snd A B)
  | yes {A : Type} (b : Bool) : Op (fun _ : A => b)
  | ord {A : Type} (b : Ordering) : Op (fun _ : A => b)
  | cmd {A : Type} (b : Cmd) : Op (fun _ : A => b)
  | zero {A : Type} : Op (fun _ : A => (0 : Nat))
  | next : Op Nat.succ
  | prev : Op Nat.pred
  | null : Op (fun n : Nat => n == 0)
  | lt : Op (fun o : Ordering => decide (o = .lt))
  | eq : Op (fun o : Ordering => decide (o = .eq))
  | check (c : Cmd) : Op (fun t : Cmd => decide (t = c))
  | conj : Op (fun t : Bool × Bool => t.1 && t.2)
  | neg : Op Bool.not
  | nil {A B : Type} : Op (fun _ : A => ([] : List B))
  | cons {A : Type} : Op (fun t : A × List A => t.1 :: t.2)
  | empty {A : Type} : Op (@List.isEmpty A)
  | head {A : Type} : Op (fun t : List A × A => t.1.headD t.2)
  | tail {A : Type} : Op (@List.tail A)
  | none {A B : Type} : Op (fun _ : A => (Option.none : Option B))
  | some {A : Type} : Op (@Option.some A)
  | exists_ {A : Type} : Op (@Option.isSome A)
  | get {A : Type} : Op (fun t : Option A × A => t.1.getD t.2)
  | name : Op ident
  | var : Op tag
  | sym : Op (fun t : Bool × Nat => symbol t.1 t.2)

/-- The caller has a single recursive entry point. All other calls
have their own closed definition. Pairing evaluates both expressions,
whereas a conditional executes exactly one of its branches. -/
inductive Block : {A B X C : Type} → (A → B × Nat) → (X → C × Nat) → Prop
  | arg {A B X : Type} {r : A → B × Nat} : Block r (fun x : X => (x,0))
  | op {A B X C D : Type} {r : A → B × Nat} {f : X → C × Nat} {p : C → D} :
      Op p → Block r f → Block r (fun x => (p (f x).1,(f x).2))
  | pair {A B X C D : Type} {r : A → B × Nat} {f : X → C × Nat} {g : X → D × Nat} :
      Block r f → Block r g →
      Block r (fun x => (((f x).1,(g x).1),(f x).2+(g x).2))
  | branch {A B X C : Type} {r : A → B × Nat} {f : X → Bool × Nat} {g h : X → C × Nat} :
      Block r f → Block r g → Block r h →
      Block r (fun x => let z := if (f x).1 then g x else h x
                        (z.1,(f x).2+z.2))
  | bind {A B X C D : Type} {r : A → B × Nat} {f : X → C × Nat} {g : X × C → D × Nat} :
      Block r f → Block r g →
      Block r (fun x => let z := g (x,(f x).1)
                        (z.1,(f x).2+z.2))
  | recur {A B X : Type} {r : A → B × Nat} {f : X → A × Nat} :
      Block r f → Block r (fun x => ((r (f x).1).1,(f x).2+(r (f x).1).2))
  | call {A B X C D : Type} {r : A → B × Nat} {f : X → C × Nat} {g : C → D × Nat}
      {f' : C → D × Nat} (body : Block g f') (ok : ∀ i, (f' i).1 = (g i).1 ∧ (f' i).2 < (g i).2) :
      Block r f → Block r (fun x => ((g (f x).1).1,(f x).2+(g (f x).1).2))

variable {A B C D X : Type}

def Program (g : A → B × Nat) :=
  ∃ f : A → B × Nat, Block g f ∧ ∀ i, (f i).1 = (g i).1 ∧ (f i).2 < (g i).2

structure E (r : A → B × Nat) (X C : Type) where
  val : X → C × Nat
  ok : Block r val

namespace E
variable {r : A → B × Nat}
def arg : E r X X := ⟨_,.arg⟩
def op {p : C → D} (a : E r X C) (h : Op p) : E r X D := ⟨_,.op h a.ok⟩
def pair (a : E r X C) (b : E r X D) : E r X (C × D) := ⟨_,.pair a.ok b.ok⟩
def fst (a : E r X (C × D)) := a.op .first
def snd (a : E r X (C × D)) := a.op .second
def ite (b : E r X Bool) (a c : E r X C) : E r X C := ⟨_,.branch b.ok a.ok c.ok⟩
def bind (a : E r X C) (k : E r (X × C) D) : E r X D := ⟨_,.bind a.ok k.ok⟩
def recu (a : E r X A) : E r X B := ⟨_,.recur a.ok⟩
def call {g : C → D × Nat} (a : E r X C) (h : Program g) : E r X D :=
  ⟨fun x => ((g (a.val x).1).1,(a.val x).2+(g (a.val x).1).2),by
    obtain ⟨f,hf,hg⟩ := h
    exact .call hf hg a.ok⟩
def bool (b : Bool) : E r X Bool := arg.op (.yes b)
def zero : E r X Nat := arg.op .zero
def nil : E r X (List C) := arg.op .nil
def none : E r X (Option C) := arg.op .none
def get (a : E r X (Option C)) (b : E r X C) := (a.pair b).op .get
def cons (a : E r X C) (b : E r X (List C)) := (a.pair b).op .cons
def head (a : E r X (List C)) (b : E r X C) := (a.pair b).op .head
def var (n : E r X Nat) := ((bool true).pair n).op .sym
def con (n : E r X Nat) := ((bool false).pair n).op .sym
def both (a b : E r X Bool) := (a.pair b).op .conj

theorem program {g : A → B × Nat} (e : E g A B)
    (ok : ∀ i, (e.val i).1 = (g i).1 ∧ (e.val i).2 < (g i).2) : Program g :=
  ⟨e.val,e.ok,ok⟩
end E
end Qwe.Bit.Model
