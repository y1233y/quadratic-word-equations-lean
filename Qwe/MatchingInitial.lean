import Qwe.MatchingSupport

/-!
# Initial display of a valid pair

Identify just the two starting pins. The remaining pins in the first
row then have distinct images, and the fresh root gives 2n points.
-/
namespace Qwe.Rauzy.Diagram

private def identify (a b p : Pin) : Point := some (if p = b then a else p)

def place (a b : Pin) : Place := fun i d => identify a b (i,d)

private theorem distinct_images {a : Pin} (b : Pin) {l : List Pin}
    (h : l.Nodup) (ha : a ∉ l) : (l.map (identify a b)).Nodup := by
  induction l with
  | nil => exact .nil
  | cons x l ih =>
    obtain ⟨hx,h⟩ := List.nodup_cons.mp h
    rw [List.map_cons,List.nodup_cons]
    refine ⟨?_,ih h (fun m => ha (List.mem_cons_of_mem _ m))⟩
    intro m
    obtain ⟨y,hy,e⟩ := List.mem_map.mp m
    have ny : y ≠ a := fun e => ha (List.mem_cons_of_mem _ (e ▸ hy))
    have nx : x ≠ a := fun e => ha (List.mem_cons.mpr (.inl e.symm))
    have ne : y ≠ x := fun e => hx (e ▸ hy)
    simp only [identify,Option.some.injEq] at e
    split at e <;> split at e <;> grind

private theorem first_regular {x : Cell} {u : Row} (b : Pin) (h : (names (x::u)).Nodup) :
    ((gaps (place (x.name,x.sign) b) none (x::u)).map Prod.fst).Nodup := by
  let a := (x.name,x.sign)
  let rest := (x.name,!x.sign) :: pins u
  have nd : (a :: rest).Nodup := pins_nodup h
  have e : (gaps (place a b) none (x::u)).map Prod.fst =
      rest.map (identify a b) ++ [none] := by
    have eq := sources (place a b) none (x::u)
    exact (List.cons.inj eq).2.symm
  rw [e,List.nodup_append]
  obtain ⟨out,ok⟩ := List.nodup_cons.mp nd
  refine ⟨distinct_images b ok out,by simp,?_⟩
  intro y hy z hz
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp hy
  rw [List.mem_singleton.mp hz]
  simp [identify]

theorem gaps_length (m : Place) (z : Point) (u : Row) :
    (gaps m z u).length = 2 * u.length := by
  induction u with
  | nil => rfl
  | cons a u ih => simp [gaps,both,ih]; omega

theorem display_exists {s : State} (v : Valid s) (d : Distinct s) :
    ∃ F m, Regular F ∧ Displays F m s ∧ F.top.length = 2 * s.1.length := by
  obtain ⟨_x,_y,_u,_v,top,bottom,_⟩ := d
  obtain ⟨u,w⟩ := s
  cases u with
  | nil => contradiction
  | cons x u =>
    cases w with
    | nil => contradiction
    | cons y w =>
      let a := (x.name,x.sign)
      let b := (y.name,y.sign)
      let m := place a b
      let F : Frame := ⟨none,gaps m none (x::u),gaps m none (y::w)⟩
      have e : initial m none (x::u) = initial m none (y::w) := by
        change identify a b a = identify a b b
        simp [identify]
      have nd : (F.top.map Prod.fst).Nodup := first_regular b v.1
      have perm : (F.top.map Prod.fst).Perm (F.bottom.map Prod.fst) :=
        shared_support _ _ v.2 e
      exact ⟨F,m,⟨nd,perm.nodup nd,perm⟩,⟨e,.rfl,.rfl⟩,gaps_length m none (x::u)⟩

end Qwe.Rauzy.Diagram
