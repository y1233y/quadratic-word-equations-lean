import Qwe.BackDefs

/-! §4.2. Keep empty slots explicitly until both readings have been made.
The orientation flag on an empty fixed slot simply orders its two ends. -/
namespace Qwe.Dual

abbrev CTag := Nat × Nat
abbrev Link := Nat × Nat
abbrev Slot := Option Nat × Bool
abbrev Face := Option Nat × Occ × Occ

def turn {α : Type} (b : Bool) (p : α × α) : α × α := if b then p.swap else p

def face (s : Slot) (a b : Occ) : Face := (s.1,turn s.2 (a,b))

inductive Line where
  | last (s : Slot)
  | step (s : Slot) (x : Nat × Bool) (rest : Line)
deriving Repr

def faces (a b : Occ) : Line → List Face
  | .last s => [face s a b]
  | .step s (x,d) t => face s a (.inr (x,d)) :: faces (.inr (x,!d)) b t

def names : Line → List Nat
  | .last _ => []
  | .step _ x t => x.1 :: names t

def slotRow (s : Slot) : Signed.Row := match s.1 with
  | none => []
  | some i => [(.var i,s.2)]

def encode : Line → Signed.Row
  | .last s => slotRow s
  | .step s (x,d) t => slotRow s ++ (.con x,d) :: encode t

structure Reading where
  l : CTag
  r : CTag
  line : Line
deriving Repr

def Reading.faces (p : Reading) := Dual.faces (.inl p.l) (.inl p.r) p.line
def Reading.names (p : Reading) := Dual.names p.line
def Reading.ends (p : Reading) := [p.l,p.r]
def Reading.row (p : Reading) := encode p.line

def pick (b : Bool) (j : Occ × Occ) := if b then j.1 else j.2

def endAt (b : Bool) (u : List Occ) : Occ :=
  (if b then u.reverse else u).headD (.inl (0,0))

def fixed (b : Bool) (r : Rows) : List Face :=
  r.map fun e => (none, endAt b e.1, endAt b e.2)

def surround (b : Bool) (r : Rows) (bs : List (Nat × (Occ × Occ) × (Occ × Occ))) :
    List Face := fixed b r ++ bs.map (fun p => (some p.1, pick b p.2.1, pick b p.2.2))

abbrev Paired := List (Reading × Reading)
def equations (p : Paired) : Signed.Sys := p.map (Prod.map Reading.row Reading.row)
def side (b : Bool) (p : Paired) := p.map fun q => if b then q.2 else q.1

abbrev Selections := List (Nat × (Occ × Occ) × (Occ × Occ))

structure Layout (r : Rows) (cs : List CTag) (xs : List Nat)
    (bs : Selections) (p : Paired) : Prop where
  exactJ : (bs.flatMap (fun a => [a.2.1,a.2.2])).Perm (joints r)
  uniq : (bs.map Prod.fst).Nodup
  labels : ∃ (letter : CTag → Nat) (decode : Nat → Nat),
    (∀ c ∈ cs, decode (letter c) = c.1) ∧
    ∀ q ∈ p, q.1.l = q.2.l ∧ q.1.r = q.2.r ∧ letter q.1.l = letter q.1.r
  ends : ∀ b, ((side b p).flatMap Reading.ends).Perm cs
  names : ∀ b, ((side b p).flatMap Reading.names).Perm xs
  faces : ∀ b, ((side b p).flatMap Reading.faces).Perm (surround b r bs)

end Qwe.Dual
