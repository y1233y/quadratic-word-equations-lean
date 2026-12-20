import Std

/-! Alternating paths through a matching and pairs of internal ports in §4. -/
namespace Qwe.Dual

variable {A B P : Type}

abbrev Port (A B : Type) := Sum A (B × Bool)

structure Strand (A B : Type) where
  left : A
  word : List (B × Bool)
  right : A
  deriving DecidableEq, Repr

def ends (p : Strand A B) : List A := [p.left,p.right]

def adj (x : Port A B) : List (B × Bool) → Port A B → List (Port A B × Port A B)
  | [], y => [(x,y)]
  | (b,d)::w, y => (x,.inr (b,d)) :: adj (.inr (b,!d)) w y

def edges (p : Strand A B) := adj (.inl p.left) p.word (.inl p.right)

def symmList (l : List (P × P)) := l ++ l.map Prod.swap

def Same (l r : List (P × P)) := (symmList l).Perm (symmList r)

def ports (l : List (P × P)) := l.flatMap (fun p => [p.1,p.2])

def Rooted (l : List (Port A B × Port A B)) : Prop :=
  ∀ F : Port A B → Prop, (∀ a, F (.inl a)) →
    (∀ b, F (.inr (b,false)) ↔ F (.inr (b,true))) →
    (∀ p ∈ l, F p.1 ↔ F p.2) → ∀ x ∈ ports l, F x

end Qwe.Dual
namespace Qwe.Dual
variable {P Q : Type} {l r s : List (P × P)} {x y : P}

private theorem first_ports (l : List (P × P)) :
    ((symmList l).map Prod.fst).Perm (ports l) := by
  induction l with
  | nil => exact .rfl
  | cons p l ih =>
    have h : (symmList (p::l)).Perm (p :: p.swap :: symmList l) :=
      .cons _ List.perm_middle
    exact (h.map Prod.fst).trans (.cons _ (.cons _ ih))

private theorem symm_append (l r : List (P × P)) :
    (symmList (l ++ r)).Perm (symmList l ++ symmList r) := by
  simp only [symmList, List.map_append, List.append_assoc]
  exact .append_left _ (List.perm_append_comm_assoc _ _ _)

namespace Same

theorem refl (l : List (P × P)) : Same l l := List.Perm.rfl

theorem symm (h : Same l r) : Same r l := List.Perm.symm h

theorem trans (h : Same l r) (k : Same r s) : Same l s := List.Perm.trans h k

theorem of_perm (h : l.Perm r) : Same l r := h.append (h.map Prod.swap)

theorem append {u v : List (P × P)} (h : Same l r) (k : Same u v) :
    Same (l ++ u) (r ++ v) :=
  (symm_append _ _).trans ((List.Perm.append h k).trans (symm_append _ _).symm)

theorem cons (p : P × P) (h : Same l r) : Same (p :: l) (p :: r) :=
  (refl [p]).append h

theorem flip (x y : P) (l : List (P × P)) : Same ((x,y) :: l) ((y,x) :: l) :=
  (show Same [(x,y)] [(y,x)] from List.Perm.swap _ _ []).append (refl l)

theorem mem (s : Same l r) (m : (x,y) ∈ l) : (x,y) ∈ r ∨ (y,x) ∈ r := by
  have left : (x,y) ∈ symmList l := List.mem_append.mpr (.inl m)
  have right := (List.Perm.mem_iff s).mp left
  rcases List.mem_append.mp right with h | h
  · exact .inl h
  · obtain ⟨⟨a,b⟩, e, he⟩ := List.mem_map.mp h
    cases he
    exact .inr e

theorem map (s : Same l r) (f : P → Q) :
    Same (l.map (Prod.map f f)) (r.map (Prod.map f f)) := by
  simpa [Same, symmList, List.map_map, Function.comp_def, Prod.map] using
    List.Perm.map (Prod.map f f) s

theorem ports (s : Same l r) : (ports l).Perm (ports r) :=
  (first_ports l).symm.trans ((List.Perm.map Prod.fst s).trans (first_ports r))

theorem cons_inv {p : P × P} (s : Same (p :: l) (p :: r)) : Same l r := by
  have h : (p :: p.swap :: symmList l).Perm (p :: p.swap :: symmList r) :=
    (List.Perm.cons p List.perm_middle.symm).trans
      (List.Perm.trans s (.cons p List.perm_middle))
  exact h.cons_inv.cons_inv

end Same
end Qwe.Dual
