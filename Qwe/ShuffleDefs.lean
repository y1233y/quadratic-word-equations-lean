import Qwe.RauzyCore

/-! Signed chains in §13.2. Each Link has the two readings of its
following marker, in the direction of its variable. The last edge of
a chain has a separate gap, outside the markers. -/
namespace Qwe.Rauzy.Shuffle

structure Link where
  name : Nat
  sign : Bool
  top : Signed.Row
  bottom : Signed.Row
  deriving DecidableEq, Repr

structure Handle where
  tail : Cell
  neg : Bool
  opposite : Signed.Row
  deriving DecidableEq, Repr

def project (side : Bool) (a : Link) : Cell :=
  ⟨a.name,a.sign,if side then a.bottom else a.top⟩

def chain : Bool → Row → Cell → Signed.Row → Row
  | false,p,t,g => p ++ [⟨t.name,t.sign,g⟩]
  | true,[],t,g => [⟨t.name,!t.sign,g⟩]
  | true,c::p,t,g => chain true p t (Signed.bar c.gap) ++ [⟨c.name,!c.sign,g⟩]

theorem chain_names (neg : Bool) (p : Row) (last : Cell) (g : Signed.Row) :
    names (chain neg p last g) =
      if neg then (names p ++ [last.name]).reverse else names p ++ [last.name] := by
  cases neg with
  | false => simp [chain,names]
  | true =>
    induction p generalizing g with
    | nil => rfl
    | cons c p ih =>
      rw [chain,show ∀ p q : Row, names (p++q) = names p ++ names q by simp [names],ih]
      simp [names]

abbrev Links := List Link

def atoms (b : Bool) (p : Links) := p.map (project b)
def own (b : Bool) (x : Handle) (p : Links) := atoms b p ++ [x.tail]
def mate (b : Bool) (x : Handle) (p : Links) :=
  chain x.neg (atoms b p) x.tail x.opposite
theorem names_atoms (b : Bool) (p : Links) : names (atoms b p) = p.map Link.name := by
  simp [atoms,names,List.map_map,Function.comp_def,project]

structure Layout where
  x : Handle
  y : Handle
  u : Row
  v : Row
  w : Row
  z : Row

def row (b : Bool) (x y : Handle) (u v : Row) (d p q : Links) :=
  own b x p ++ u ++ mate b y (d ++ q) ++ v

def Layout.read (l : Layout) (d p q : Links) : State :=
  (row false l.x l.y l.u l.v d p q,row true l.y l.x l.w l.z d q p)

def Layout.start (l : Layout) (p q : Links) := l.read [] p q

end Qwe.Rauzy.Shuffle
