import Qwe.RauzyCore

/-!
# Matching coordinates for ordinary moves, §6.1

Each point is either the root or a named endpoint. A placement may
identify endpoints of different variables. For each gap we store
both directions together with the word read in that direction.
-/
namespace Qwe.Rauzy.Diagram

abbrev Point := Option (Nat × Bool)
abbrev Place := Nat → Bool → Point
abbrev Arc := Point × Point × Signed.Row
abbrev Pair := Point × Point

def entry (m : Place) (x : Cell) := m x.name x.sign
def exit (m : Place) (x : Cell) := m x.name (!x.sign)

def initial (m : Place) (z : Point) : Row → Point
  | [] => z
  | x::_ => entry m x

def front (m : Place) (z : Point) : Row → Point
  | [] => z
  | x::_ => exit m x

def both (a b : Point) (g : Signed.Row) : List Arc :=
  [(a,b,g),(b,a,Signed.bar g)]

def mates (a b : Point) : List Pair := [(a,b),(b,a)]

def gaps (m : Place) (z : Point) : Row → List Arc
  | [] => []
  | x::u => both (exit m x) (initial m z u) x.gap ++ gaps m z u

def pairs (m : Place) (u : Row) : List Pair :=
  (names u).flatMap fun x => mates (m x false) (m x true)

/-- For the bottom winning row this is L. For the top winning row
    this is R₀. The head's *finish* is paired with the root. -/
def auxiliary (m : Place) (z : Point) (u : Row) :=
  mates z (front m z u) ++ pairs m u.tail

structure Frame where
  root : Point
  top : List Arc
  bottom : List Arc

def Frame.row (F : Frame) (b : Bool) := if b then F.bottom else F.top

def side (s : State) (b : Bool) := if b then s.2 else s.1

structure Displays (F : Frame) (m : Place) (s : State) : Prop where
  meet : initial m F.root s.1 = initial m F.root s.2
  top : (gaps m F.root s.1).Perm F.top
  bottom : (gaps m F.root s.2).Perm F.bottom

structure Regular (F : Frame) : Prop where
  top : (F.top.map Prod.fst).Nodup
  bottom : (F.bottom.map Prod.fst).Nodup
  shared : (F.top.map Prod.fst).Perm (F.bottom.map Prod.fst)

/-- Winning side b is false for top, true for bottom. The two
    memberships give precisely b' = R₀(B(b)) or a' = L(T(a)). -/
structure Formula (F : Frame) (m m' : Place) (s : State) (b : Bool) (t : State) : Prop where
  fixed : auxiliary m' F.root (side t b) = auxiliary m F.root (side s b)
  winner : front m' F.root (side t b) = front m F.root (side s b)
  gap : ∃ y ys, side s (!b) = y :: ys ∧
    (front m F.root (side s (!b)), initial m' F.root (side t (!b)), y.gap) ∈ F.row (!b)
  next : (initial m' F.root (side t (!b)), front m' F.root (side t (!b))) ∈
    auxiliary m F.root (side s b)

inductive Transport (F : Frame) : State → Place → List Act → State → Place → Prop where
  | nil {s : State} {m : Place} : Displays F m s → Transport F s m [] s m
  | cons {s t u : State} {m m' m'' : Place} {a : Act} {as : List Act} :
      Displays F m s → Move s a t → Formula F m m' s a.1 t →
      Transport F t m' as u m'' → Transport F s m (a::as) u m''

theorem both_reverse (a b : Point) (g : Signed.Row) :
    (both b a (Signed.bar g)).Perm (both a b g) := by
  rw [both,both,Signed.bar_bar]
  exact .swap _ _ []

theorem gaps_append (m : Place) (z : Point) (u v : Row) :
    gaps m z (u ++ v) = gaps m (initial m z v) u ++ gaps m z v := by
  induction u with
  | nil => rfl
  | cons x u ih =>
    rw [List.cons_append,gaps,gaps,ih,List.append_assoc]
    cases u <;> rfl

end Qwe.Rauzy.Diagram
