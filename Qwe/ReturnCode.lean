import Qwe.ReturnInsert

/-! A numeric insertion test reads exactly the signed row of the
corresponding ordered projection, for any original variable names. -/
namespace Qwe.Rauzy.Return.Template
open Select
variable {s : State} {d : Bool} {u v : List Nat} {x y : Nat}

structure Base (s : State) (d : Bool) (u : List Nat) : Prop where
  std : Standard s
  clean : Clean s
  top : GoodList s d u
  bot : GoodList s (!d) u.reverse
  len : u.length = 5
  sign : ∀ i ∈ u, Negative.negative (forget s) i = fixed (u.idxOf i)

def token (s : State) (d : Bool) (u : List Nat) (x : Nat) : Local.Cell :=
  ⟨slot s d u x,slot s (!d) u.reverse x,!(Negative.negative (forget s) x)⟩

def assign (u : List Nat) (x y i : Nat) :=
  if i = 6 then y else if i = 5 then x else u[i]?.getD 0

theorem read_map {f : Nat → Nat} {g : Nat → Bool} (nd : (u.map f).Nodup)
    (same : ∀ i, i ∈ u ↔ i ∈ v)
    (sign : ∀ i ∈ u, Negative.negative (forget s) (f i) = g i) :
    Near.code s (u.map f) (v.map f) = read u v g := by
  rw [Near.code,List.map_map,read]
  apply List.map_congr_left
  intro i m
  have mi := (same i).mpr m
  have small := List.idxOf_lt_length_of_mem mi
  have len : u.idxOf i < (u.map f).length := by simpa using small
  have ht := nd.idxOf_getElem _ len
  rw [List.getElem_map,List.getElem_idxOf] at ht
  simp [sign i mi,ht]

theorem clean_map {f : Nat → Nat} {g : Nat → Bool} (clean : Clean s)
    (top : GoodList s d (u.map f)) (bot : GoodList s (!d) (v.map f))
    (same : ∀ i, i ∈ u ↔ i ∈ v)
    (sign : ∀ i ∈ u, Negative.negative (forget s) (f i) = g i) :
    read u v g ∉ Local.required := by
  have sub : ∀ i, i ∈ u.map f ↔ i ∈ v.map f := by simp [same]
  have nd : (u.map f).Nodup := top.1.imp (fun {i j} lt eq => by subst j; omega)
  rw [←read_map nd same sign]
  exact ordered_fail clean d _ _ top.2.1 sub top.2.2 bot.2.2 top.1 bot.1

theorem add_map (f : Nat → Nat) (n : Nat) :
    (add u n x).map f = add (u.map f) n (f x) := by
  simp only [add,List.map_append,List.map_cons,List.map_take,List.map_drop]

theorem Base.map (h : Base s d u) (x y) : anchors.map (assign u x y) = u := by
  have len := h.len
  apply List.ext_getElem
  · rw [List.length_map]; exact len.symm
  intro i hi g
  rw [List.getElem_map]
  have small : i < 5 := by omega
  have id : anchors[i] = i := by
    change (List.range 5)[i] = i
    exact List.getElem_range _
  refine (congrArg (assign u x y) id).trans ?_
  simp [assign,show i ≠ 5 by omega,show i ≠ 6 by omega,g]

theorem Base.map_sign (h : Base s d u) (x y : Nat) (i) (hi : i ∈ anchors) :
    Negative.negative (forget s) (assign u x y i) =
    signs (token s d u x) (token s d u y) i := by
  have small : i < 5 := List.mem_range.mp (show i ∈ List.range 5 from hi)
  have valid : i < u.length := by rw [h.len]; exact small
  have nd : u.Nodup := h.top.1.imp (fun {i j} lt eq => by subst j; omega)
  simp [assign,signs,show i ≠ 5 by omega,show i ≠ 6 by omega,valid,h.sign _ (List.getElem_mem valid),
    nd.idxOf_getElem]

theorem Base.one_ok (h : Base s d u) (mx : Mem s x) (fresh : x ∉ u) :
    one (token s d u x) ∉ Local.required := by
  unfold one
  apply clean_map (f := assign u x x) (d := d) h.clean
  · rw [add_map,h.map]
    exact (sorted_position h.std.ok h.top mx fresh).1
  · rw [add_map,List.map_reverse,h.map]
    exact (sorted_position h.std.ok h.bot mx (by simpa)).1
  · simp only [add_mem,List.mem_reverse]; simp
  · intro i hi
    rcases add_mem.mp hi with rfl|m
    · simp [assign,signs,token]
    · exact h.map_sign x x i m

theorem Base.two_ok (h : Base s d u) (mx : Mem s x) (fresh : x ∉ u)
    (my : Mem s y) (off : y ∉ u) (ne : x ≠ y) :
    two (token s d u x) (token s d u y)
      (decide (pos s d x < pos s d y)) (decide (pos s (!d) x < pos s (!d) y)) ∉ Local.required := by
  unfold two
  apply clean_map (f := assign u x y) (d := d) h.clean
  · rw [add_map,add_map,h.map]
    have a := (sorted_position h.std.ok h.top mx fresh).1
    have b := (sorted_position h.std.ok a my (by simp [place,add_mem,off,ne.symm])).1
    rw [place,place,slot_add] at b
    exact b
  · rw [add_map,add_map,List.map_reverse,h.map]
    have a := (sorted_position h.std.ok h.bot mx (by simpa)).1
    have b := (sorted_position h.std.ok a my (by simp [place,add_mem,off,ne.symm])).1
    rw [place,place,slot_add] at b
    exact b
  · simp [add_mem]
  · intro i hi
    rcases add_mem.mp hi with rfl|m
    · simp [assign,signs,token]
    rcases add_mem.mp m with rfl|m
    · simp [assign,signs,token]
    · exact h.map_sign x y i m

end Qwe.Rauzy.Return.Template
