import Qwe.Layout
import Qwe.Inputs

namespace Qwe.Dual
abbrev LP := Port CTag Link
abbrev KP := Port (Occ × Occ) Link
def len (g : Val) (x : Nat) := (g x).length
def dots (x : Nat) (n : Nat) : List Link := (List.range n).map (x,·)
def ins {A : Type} (b : Bool) (l : List Link) : List (Port A Link) :=
  l.map fun i => .inr (i,b)

def letters (g : Val) : Occ → List LP
  | .inl c => [.inl c]
  | .inr (x,b) => ins b (dots x (len g x))
def lr (g : Val) (u : List Occ) := u.flatMap (letters g)
def inner (g : Val) : Occ → List KP
  | .inl _ => []
  | .inr (x,b) => ins b (dots x (len g x - 1))
def cuts (g : Val) : List Occ → List KP
  | [] => []
  | [a] => inner g a
  | a :: b :: u => inner g a ++ .inl (a,b) :: cuts g (b::u)

def matchRows {A : Type} (f : List Occ → List A) (r : Rows) :=
  r.flatMap fun e => (f e.1).zip (f e.2)

def explicit (g : Val) (b : Bool) (x : Nat) : Link :=
  (x,if b then len g x - 1 else 0)
def push (b : Bool) (i : Link) : Link := (i.1,if b then i.2 else i.2+1)
def outer (g : Val) (b : Bool) : Occ → LP
  | .inl c => .inl c
  | .inr (x,d) => .inr (explicit g b x,d)
def transport (g : Val) (b : Bool) : KP → LP
  | .inl j => outer g b (pick b j)
  | .inr (i,d) => .inr (push b i,d)
def colour (g : Val) : LP → Nat
  | .inl c => c.1
  | .inr ((x,j),_) => (g x)[j]?.getD 0
def heads (r : Rows) (b : Bool) := (fixed b r).map Prod.snd
def soundRows (g : Val) (r : Rows) :=
  ∀ e ∈ r, e.1 ≠ [] ∧ e.2 ≠ [] ∧
    (∀ x d, Sum.inr (x,d) ∈ e.1 ++ e.2 → g x ≠ []) ∧
    eval g (e.1.map untag) = eval g (e.2.map untag)
end Qwe.Dual


namespace Qwe.Dual
abbrev Spell := Nat → List (Link × Bool)
def phrase (w : Spell) : Option Nat → List (Link × Bool)
  | none => []
  | some i => w i

def moveLetters (b : Bool) (w : List (Link × Bool)) := w.map (Prod.map (push b) id)

def inflate (g : Val) (b : Bool) (w : Spell) (v : Face) : List (LP × LP) :=
  adj (outer g b v.2.1) (moveLetters b (phrase w v.1)) (outer g b v.2.2)

def collection {A B : Type} (cs : List A) (xs : List B) : List (Port A B) :=
  cs.map Sum.inl ++ xs.flatMap (fun x => [Sum.inr (x,false), Sum.inr (x,true)])

def internals (g : Val) (xs : List Nat) :=
  xs.flatMap (fun x => dots x (len g x - 1))
def allLinks (g : Val) (xs : List Nat) :=
  xs.flatMap (fun x => dots x (len g x))
end Qwe.Dual
