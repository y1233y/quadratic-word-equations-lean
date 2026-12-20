import Qwe.InvColorRow

/-! Assign the prescribed tones to the displayed graph. Of the pins
and the root, removing just the first pin of the top row leaves a
bijection with the point set. The omitted pin and the first bottom
pin have the same initial color. -/
namespace Qwe.Rauzy.Inversion
open Diagram

variable {F : Frame} {m : Place} {s : State} {u : Row} {x : Bits} {a : Bool}

private def keys (u : Row) := (pins u).map some ++ [none]

private def atPoint (m : Place) (z : Point) : Option Pin → Point
  | none => z
  | some (i,b) => m i b

private def hue (u : Row) (x : Bits) (a : Bool) : Option Pin → Bool
  | none => a ^^ Chords.parity (names u) x
  | some (i,b) => tone u x a i b

private theorem pin_mem (u : Row) (i : Nat) (b : Bool) :
    some (i,b) ∈ keys u ↔ i ∈ names u := by
  simp only [keys,List.mem_append,List.mem_map,List.mem_singleton,Option.some.injEq,
    reduceCtorEq,or_false]
  constructor
  · rintro ⟨_,h,rfl⟩
    obtain ⟨w,hw,eq⟩ := List.mem_flatMap.mp h
    simp at eq
    exact List.mem_map.mpr ⟨w,hw,by grind⟩
  · intro h
    obtain ⟨w,hw,rfl⟩ := List.mem_map.mp h
    refine ⟨_,List.mem_flatMap.mpr ⟨w,hw,?_⟩,rfl⟩
    have split : b = w.sign ∨ b = !w.sign := (by decide : ∀ i j : Bool, i = j ∨ i = !j) _ _
    simpa using split

private theorem key_image (m : Place) (z : Point) (u : Row) :
    (keys u).map (atPoint m z) = initial m z u :: (gaps m z u).map Prod.fst := by
  rw [←sources,keys,List.map_append,List.map_map]
  rfl

private theorem assign {l : List (Option Pin)} (m : Place) (z : Point)
    (nd : (l.map (atPoint m z)).Nodup) (paint : Option Pin → Bool) :
    ∃ c : Color, ∀ p ∈ l, c (atPoint m z p) = paint p := by
  induction l with
  | nil => exact ⟨fun _ => false,by simp⟩
  | cons p l ih =>
    obtain ⟨no,tail⟩ := List.nodup_cons.mp nd
    obtain ⟨c,ok⟩ := ih tail
    refine ⟨fun i => if i = atPoint m z p then paint p else c i,?_⟩
    intro q h
    rcases List.mem_cons.mp h with rfl|mem
    · simp
    · exact (ite_eq_right (fun e => no (List.mem_map.mpr ⟨q,mem,e⟩))).trans (ok _ mem)

private theorem ordered {w y : Cell} {v : Row} (d : Displays F m (w::u,y::v))
    (r : Regular F) (valid : Valid (w::u,y::v)) (ne : w.name ≠ y.name)
    (k : Kernel (mat (w::u,y::v)) (names (w::u)) x) (a : Bool) :
    ∃ c : Color, Reads m F.root c (w::u) x a := by
  let l : List (Option Pin) := some (w.name,!w.sign) :: keys u
  have split : keys (w::u) = some (w.name,w.sign) :: l := rfl
  have eq : l.map (atPoint m F.root) = (gaps m F.root (w::u)).map Prod.fst :=
    (List.cons.inj (key_image m F.root (w::u))).2
  have nd : (l.map (atPoint m F.root)).Nodup := by
    rw [eq]
    exact (d.top.map Prod.fst).symm.nodup r.top
  obtain ⟨c,paint⟩ := assign m F.root nd (hue (w::u) x a)
  have ymem : y.name ∈ names (w::u) := valid.2.mem_iff.mpr List.mem_cons_self
  have hy : some (y.name,y.sign) ∈ l := by
    have mem := (pin_mem _ _ y.sign).mpr ymem
    rw [split] at mem
    exact (List.mem_cons.mp mem).resolve_left (by simp [ne.symm])
  have start : c (entry m w) = a := by
    have meet : entry m w = entry m y := d.meet
    rw [meet]
    exact (paint _ hy).trans (((tone_iff valid ymem a y.sign x).mp (k _ ymem)).trans
      (tone_head y v x a))
  refine ⟨c,⟨paint none (by simp [l,keys]),?_⟩⟩
  intro i hi b
  have mem := (pin_mem _ _ b).mpr hi
  rw [split] at mem
  rcases List.mem_cons.mp mem with eq|tail
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj eq)
    exact start.trans (tone_head ..).symm
  · exact paint _ tail

theorem paint_exists (d : Displays F m s) (r : Regular F) (v : Proper s)
    (k : Kernel (mat s) (names s.1) x) (a : Bool) :
    ∃ c : Color, Reads m F.root c s.1 x a := by
  obtain ⟨w,y,u,t,h,g,ne⟩ := Trace.opposed v.2.1 false
  rcases s with ⟨left,right⟩
  change left = _ at h
  change right = _ at g
  subst left right
  exact ordered d r v.1 ne k a

theorem pin_points (d : Displays F m s) (r : Regular F) (v : Proper s)
    (i : Nat) (hi : i ∈ names s.1) (b : Bool) : m i b ∈ F.points := by
  have mem := List.mem_map_of_mem (f := atPoint m F.root) ((pin_mem _ _ b).mpr hi)
  rw [key_image] at mem
  rcases List.mem_cons.mp mem with first|rest
  · have g : Trace.Good F m s := ⟨r,d,v.1,v.2.1⟩
    change m i b = initial m F.root s.1 at first
    rw [first]
    exact g.origin_mem
  · exact (d.top.map Prod.fst).mem_iff.mp rest

theorem point_cases (d : Displays F m s) {p : Point} (hp : p ∈ F.points) :
    p = F.root ∨ ∃ i ∈ names s.1, ∃ b, p = m i b := by
  have mem : p ∈ (keys s.1).map (atPoint m F.root) := by
    rw [key_image]
    exact List.mem_cons_of_mem _ ((d.top.map Prod.fst).mem_iff.mpr hp)
  obtain ⟨_|⟨i,b⟩,h,rfl⟩ := List.mem_map.mp mem
  · exact .inl rfl
  · exact .inr ⟨i,(pin_mem _ _ b).mp h,b,rfl⟩

end Qwe.Rauzy.Inversion
