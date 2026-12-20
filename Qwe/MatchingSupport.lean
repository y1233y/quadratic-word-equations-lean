import Qwe.MatchingDefs

/-! Endpoint lists and perfect matching supports in §6.1. -/
namespace Qwe.Rauzy.Diagram

abbrev Pin := Nat × Bool

def pins (u : Row) := u.flatMap (fun x => [(x.name,x.sign),(x.name,!x.sign)])

def ends (m : Place) (u : Row) := (pins u).map (fun p => m p.1 p.2)

variable {u v : Row} {x : Cell} {m : Place} {z : Point}

theorem pins_cons : pins (x :: u) = (x.name,x.sign) :: (x.name,!x.sign) :: pins u := rfl

theorem ends_cons : ends m (x :: u) = entry m x :: exit m x :: ends m u := rfl

theorem sources (m : Place) (z : Point) (u : Row) :
    ends m u ++ [z] = initial m z u :: (gaps m z u).map Prod.fst := by
  induction u with
  | nil => rfl
  | cons x u ih =>
    rw [ends_cons,List.cons_append,List.cons_append,ih]
    rfl

theorem pairs_support (m : Place) (u : Row) :
    ((pairs m u).map Prod.fst).Perm (ends m u) := by
  induction u with
  | nil => exact .rfl
  | cons x u ih =>
    change (m x.name false :: m x.name true :: (pairs m u).map Prod.fst).Perm _
    rw [ends_cons,entry,exit]
    cases x.sign with
    | false => exact .cons _ (.cons _ ih)
    | true => exact (List.Perm.swap _ _ _).trans (.cons _ (.cons _ ih))

theorem ends_perm (m : Place) (h : (names u).Perm (names v)) :
    (ends m u).Perm (ends m v) := by
  have h' : (pairs m u).Perm (pairs m v) :=
    h.flatMap_right (fun i => mates (m i false) (m i true))
  exact (pairs_support m u).symm.trans ((h'.map Prod.fst).trans (pairs_support m v))

theorem shared_support (m : Place) (z : Point) (h : (names u).Perm (names v))
    (meet : initial m z u = initial m z v) :
    ((gaps m z u).map Prod.fst).Perm ((gaps m z v).map Prod.fst) := by
  have p := (ends_perm m h).append_right [z]
  rw [sources,sources,meet] at p
  exact p.cons_inv

theorem auxiliary_support (m : Place) (z : Point) (ne : u ≠ []) :
    ((auxiliary m z u).map Prod.fst).Perm ((gaps m z u).map Prod.fst) := by
  cases u with
  | nil => contradiction
  | cons x u =>
    have eq := (List.cons.inj (by
      rw [← sources,ends_cons]; rfl :
      initial m z (x::u) :: (gaps m z (x::u)).map Prod.fst =
        initial m z (x::u) :: (exit m x :: ends m u) ++ [z])).2
    rw [eq]
    change (z :: exit m x :: (pairs m u).map Prod.fst).Perm _
    exact (List.Perm.cons z (List.Perm.cons _ (pairs_support m u))).trans
      (List.perm_append_comm (l₁ := [z]) (l₂ := exit m x :: ends m u))

theorem pins_nodup (h : (names u).Nodup) : (pins u).Nodup := by
  induction u with
  | nil => exact .nil
  | cons a u ih =>
    obtain ⟨fresh,tail⟩ := List.nodup_cons.mp h
    have out (d : Bool) : (a.name,d) ∉ pins u := by
      intro m
      obtain ⟨x,hx,eq⟩ := List.mem_flatMap.mp m
      have ex : a.name = x.name := by simp at eq; grind
      exact fresh (List.mem_map.mpr ⟨x,hx,ex.symm⟩)
    rw [pins_cons,List.nodup_cons,List.nodup_cons]
    exact ⟨by simp [out],out _,ih tail⟩

end Qwe.Rauzy.Diagram
