import Qwe.Quadratic

/-! Unsigned systems in §4 and the auxiliary balanced systems in §5. -/
namespace Qwe

abbrev System := List Eqn

def sysSize (s : System) := s.length + (s.map size).sum

def sysOcc (i : Nat) (s : System) := (s.map fun e => occ i e.1 + occ i e.2).sum

def sysQuad (s : System) : Prop := ∀ i, sysOcc i s ≤ 2

def sysSolves (h : Val) (s : System) : Prop := ∀ e ∈ s, Solves h e

def common (h : Val) (s : System) := (s.map fun e => (eval h e.1).length).sum

namespace Signed

abbrev Letter := Nat × Bool
abbrev Token := Sym × Bool
abbrev Row := List Token
abbrev Sys := List (Row × Row)
abbrev Assignment := Nat → List Letter

def bar {α : Type} (w : List (α × Bool)) := w.reverse.map (fun p => (p.1, !p.2))

@[simp] theorem bar_length {α : Type} (w : List (α × Bool)) : (bar w).length = w.length := by
  simp [bar]

@[simp] theorem bar_append {α : Type} (w v : List (α × Bool)) :
    bar (w ++ v) = bar v ++ bar w := by simp [bar]

@[simp] theorem bar_bar {α : Type} (w : List (α × Bool)) : bar (bar w) = w := by
  simp [bar, List.map_reverse, Function.comp_def]

def read (h : Assignment) (x : Token) : List Letter :=
  let w := match x.1 with
    | .var i => h i
    | .con c => [(c,false)]
  if x.2 then bar w else w

def expand (h : Assignment) (u : Row) := u.flatMap (read h)
def Solves (h : Assignment) (s : Sys) : Prop := ∀ e ∈ s, expand h e.1 = expand h e.2
def H (h : Assignment) (s : Sys) := (s.map fun e => (expand h e.1).length).sum
def size (s : Sys) := s.length + (s.map fun e => e.1.length + e.2.length).sum
def Balanced (s : Sys) : Prop :=
  ∀ x, let a := occ x ((s.flatMap Prod.fst).map Prod.fst)
       let b := occ x ((s.flatMap Prod.snd).map Prod.fst)
       (a = 0 ∧ b = 0) ∨ (a = 1 ∧ b = 1)

end Signed
end Qwe
