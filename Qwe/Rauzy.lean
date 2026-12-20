import Qwe.Negative
import Qwe.Systems

/-! Ordinary Rauzy moves, §5.2. A cell retains its entire following
gap as a signed word. Distinct auxiliary constants can be used for
the initial labels, and gaps can also contain removed occurrences. -/
namespace Qwe.Rauzy

structure Cell where
  name : Nat
  sign : Bool
  gap : Signed.Row
  deriving DecidableEq, Repr

abbrev Row := List Cell
abbrev State := Row × Row
abbrev Act := Bool × Negative.Event

def names (u : Row) := u.map Cell.name
def signAt (u : Row) (i : Nat) : Bool :=
  ((u.find? (fun c => c.name == i)).map Cell.sign).getD false

def strip (u : Row) : Negative.Row := ⟨names u,signAt u⟩
def forget (s : State) : Negative.State := (strip s.1,strip s.2)

def Valid (s : State) := (names s.1).Nodup ∧ (names s.1).Perm (names s.2)
def Distinct (s : State) := Negative.Distinct (forget s)
def Irred (s : State) : Prop :=
  ∀ k, 0 < k → k < s.1.length →
    ¬ ((names s.1).take k).Perm ((names s.2).take k)

def AllPos (s : State) : Prop :=
  ∀ i ∈ names s.1, signAt s.1 i = signAt s.2 i

inductive Win : Row → Row → Row → Prop where
  | pos {x y : Cell} {g : Signed.Row} {w u v : Row}
      (diff : x.name ≠ y.name) :
      Win (x::w) (y :: (u ++ ⟨x.name,x.sign,g⟩ :: v))
        (u ++ y :: ⟨x.name,x.sign,g⟩ :: v)
  | neg {x y : Cell} {g : Signed.Row} {w u v : Row}
      (diff : x.name ≠ y.name) :
      Win (x::w) (y :: (u ++ ⟨x.name,!x.sign,g⟩ :: v))
        (u ++ ⟨x.name,!x.sign,Signed.bar y.gap⟩ :: ⟨y.name,!y.sign,g⟩ :: v)


/-- false is a top win, true a bottom win. -/
inductive Turn : State → Bool → State → Prop where
  | top {u v v' : Row} (w : Win u v v') (ok : Distinct (u,v')) :
      Turn (u,v) false (u,v')
  | bottom {u v u' : Row} (w : Win v u u') (ok : Distinct (u',v)) :
      Turn (u,v) true (u',v)

def event (s : State) (b : Bool) : Negative.Event :=
  let u := if b then s.2 else s.1
  let v := if b then s.1 else s.2
  Negative.event (signAt u) (signAt v) ((names u).headD 0) ((names v).headD 0)

def Move (s : State) (a : Act) (t : State) : Prop :=
  Turn s a.1 t ∧ a.2 = event s a.1

inductive Path : State → List Act → State → Prop where
  | nil (s : State) : Path s [] s
  | cons {s t u : State} {a : Act} {as : List Act} :
      Move s a t → Path t as u → Path s (a :: as) u

def runs : List Act → Nat
  | [] => 0
  | [_] => 1
  | a :: b :: more => (if a.1 = b.1 then 0 else 1) + runs (b::more)

def OnlyS (as : List Act) : Prop := ∀ a ∈ as, a.2.negWin = false

def paint (f : Nat → Nat) (d : Nat → Bool) (x : Cell) : Cell :=
  ⟨f x.name,x.sign != d x.name,x.gap⟩
def rename (f : Nat → Nat) (d : Nat → Bool) (s : State) : State :=
  (s.1.map (paint f d),s.2.map (paint f d))

def Equivalent (s t : State) : Prop :=
  ∃ (f : Nat → Nat) (d : Nat → Bool), (∀ x y, f x = f y → x = y) ∧
    (∀ y, ∃ x, f x = y) ∧ rename f d s = t

def Cost (k : Nat) (s t : State) : Prop :=
  ∃ us u, Path s us u ∧ Equivalent u t ∧ runs us ≤ k

def Proposition11 (C : Nat) : Prop :=
  ∀ {s t : State} {as : List Act}, Valid s → Distinct s → Irred t →
    Path s as t → Cost (C * s.1.length ^ 12) s t

end Qwe.Rauzy
