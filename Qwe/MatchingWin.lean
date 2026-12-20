import Qwe.MatchingDefs

/-! Local calculation at the winning head in both signs. -/
namespace Qwe.Rauzy.Diagram

variable {m : Place} {x y : Cell} {w u v : Row} {z p : Point}

def shift (m : Place) (x : Cell) (p : Point) : Place :=
  fun i d => if i = x.name ∧ d = x.sign then p else m i d

@[simp] theorem shifted_entry (m : Place) (x : Cell) (p : Point) :
    entry (shift m x p) x = p := by simp [entry,shift]

@[simp] theorem shifted_exit (m : Place) (x : Cell) (p : Point) :
    exit (shift m x p) x = exit m x := by simp [exit,shift]

private theorem elsewhere {i : Nat} (h : i ≠ x.name) (m : Place) (p : Point) :
    shift m x p i = m i := by funext d; simp [shift,h]

private theorem initial_shift (h : x.name ∉ names u) :
    initial (shift m x p) z u = initial m z u := by
  cases u with
  | nil => rfl
  | cons a u =>
    have ne : a.name ≠ x.name := fun e => h (e ▸ List.mem_cons_self)
    rw [initial,initial,entry,entry,elsewhere ne]

private theorem gaps_shift (h : x.name ∉ names u) :
    gaps (shift m x p) z u = gaps m z u := by
  induction u with
  | nil => rfl
  | cons a u ih =>
    have ne : a.name ≠ x.name := fun e => h (e ▸ List.mem_cons_self)
    have miss : x.name ∉ names u := fun m => h (List.mem_cons_of_mem _ m)
    rw [gaps,gaps,exit,exit,elsewhere ne,initial_shift miss,ih miss]

private theorem pairs_shift (h : x.name ∉ names u) :
    pairs (shift m x p) u = pairs m u := by
  induction u with
  | nil => rfl
  | cons a u ih =>
    have ne : a.name ≠ x.name := fun e => h (e ▸ List.mem_cons_self)
    have miss : x.name ∉ names u := fun m => h (List.mem_cons_of_mem _ m)
    change mates (shift m x p a.name false) (shift m x p a.name true) ++
      pairs (shift m x p) u = _ ++ pairs m u
    rw [elsewhere ne,ih miss]

private theorem restore (h : x.name ∉ names u) {r s : Row}
    (eq : initial (shift m x p) z s = initial m z r) :
    initial (shift m x p) z (u ++ s) = initial m z (u ++ r) ∧
    gaps (shift m x p) z (u ++ s) = gaps m (initial m z r) u ++ gaps (shift m x p) z s := by
  refine ⟨?_,by rw [gaps_append,eq,gaps_shift h]⟩
  cases u with
  | nil => exact eq
  | cons a u =>
    have ne : a.name ≠ x.name := fun e => h (e ▸ List.mem_cons_self)
    simp only [List.cons_append,initial,entry,elsewhere ne]

/-- Output of a win, in winner-first order. The new start of both
    rows is the far endpoint of the loser's old first gap. -/
structure Update (m m' : Place) (z : Point) (w l l' : Row) : Prop where
  winner : front m' z w = front m z w
  fixed : auxiliary m' z w = auxiliary m z w
  start : initial m' z w = initial m z l.tail
  meet : initial m' z l' = initial m z l.tail
  retained : gaps m' z w = gaps m z w
  changed : (gaps m' z l').Perm (gaps m z l)

private theorem unchanged {l l' : Row} (h : x.name ∉ names w)
    (meet : initial (shift m x (initial m z l.tail)) z l' = initial m z l.tail)
    (changed : (gaps (shift m x (initial m z l.tail)) z l').Perm (gaps m z l)) :
    Update m (shift m x (initial m z l.tail)) z (x::w) l l' := by
  refine ⟨shifted_exit _ _ _,?_,shifted_entry _ _ _,meet,?_,changed⟩
  · simp only [auxiliary,front,shifted_exit,List.tail_cons,pairs_shift h]
  · rw [gaps,gaps,shifted_exit,initial_shift h,gaps_shift h]

def advance (m : Place) (z : Point) (w l : Row) :=
  match w with
  | [] => m
  | x::_ => shift m x (initial m z l.tail)

private theorem positive {g : Signed.Row}
    (different : x.name ≠ y.name) (same : entry m x = entry m y)
    (hu : x.name ∉ names u) (hv : x.name ∉ names v) (hw : x.name ∉ names w) :
    Update m (advance m z (x::w) (y :: (u ++ ⟨x.name,x.sign,g⟩ :: v))) z (x::w) (y :: (u ++ ⟨x.name,x.sign,g⟩ :: v))
      (u ++ y :: ⟨x.name,x.sign,g⟩ :: v) := by
  let c : Cell := ⟨x.name,x.sign,g⟩
  let p := initial m z (u ++ c :: v)
  have origin : initial (shift m x p) z (y::c::v) = initial m z (c::v) := by
    change shift m x p y.name y.sign = entry m x
    rw [elsewhere different.symm]
    exact same.symm
  obtain ⟨a,b⟩ := restore hu origin
  refine unchanged hw a ?_
  change (gaps (shift m x p) z (u ++ y :: c :: v)).Perm (gaps m z (y :: (u ++ c :: v)))
  have eq : exit (shift m x p) y = exit m y := by
    rw [exit,exit,elsewhere different.symm]
  rw [b]
  simp only [gaps]
  rw [gaps_append,gaps,initial_shift hv,gaps_shift hv,eq]
  change (_ ++ (both (exit m y) (entry (shift m x p) x) _ ++
      (both (exit (shift m x p) x) _ _ ++ _))).Perm _
  rw [shifted_entry,shifted_exit]
  exact List.perm_append_comm_assoc _ _ _

private theorem negative {g : Signed.Row}
    (different : x.name ≠ y.name) (same : entry m x = entry m y)
    (hu : x.name ∉ names u) (hv : x.name ∉ names v) (hw : x.name ∉ names w) :
    Update m (advance m z (x::w) (y :: (u ++ ⟨x.name,!x.sign,g⟩ :: v))) z (x::w) (y :: (u ++ ⟨x.name,!x.sign,g⟩ :: v))
      (u ++ ⟨x.name,!x.sign,Signed.bar y.gap⟩ :: ⟨y.name,!y.sign,g⟩ :: v) := by
  let c : Cell := ⟨x.name,!x.sign,g⟩
  let d : Cell := ⟨x.name,!x.sign,Signed.bar y.gap⟩
  let e : Cell := ⟨y.name,!y.sign,g⟩
  let p := initial m z (u ++ c :: v)
  have origin : initial (shift m x p) z (d::e::v) = initial m z (c::v) :=
    shifted_exit _ _ _
  obtain ⟨a,b⟩ := restore hu origin
  refine unchanged hw a ?_
  change (gaps (shift m x p) z (u ++ d :: e :: v)).Perm (gaps m z (y :: (u ++ c :: v)))
  have eq : initial (shift m x p) z (e::v) = exit m y := by
    change shift m x p y.name (!y.sign) = _
    rw [elsewhere different.symm]
    rfl
  have first : exit (shift m x p) d = p := by
    change shift m x p x.name (!(!x.sign)) = _
    rw [Bool.not_not]
    exact shifted_entry _ _ _
  have second : exit (shift m x p) e = exit m c := by
    change shift m x p y.name (!(!y.sign)) = m x.name (!(!x.sign))
    rw [elsewhere different.symm,Bool.not_not,Bool.not_not]
    exact same.symm
  rw [b]
  simp only [gaps]
  rw [gaps_append,gaps,initial_shift hv,gaps_shift hv,eq,first,second]
  exact (List.Perm.append_left _ ((both_reverse (exit m y) p y.gap).append_right _)).trans
    (List.perm_append_comm_assoc _ _ _)

private theorem fresh {c : Cell} (nd : (names (y :: (u ++ c :: v))).Nodup) :
    c.name ∉ names u ∧ c.name ∉ names v := by
  simp only [names,List.map_cons,List.map_append,List.nodup_cons,List.nodup_append] at nd
  exact ⟨fun h => nd.2.2.2 _ h _ List.mem_cons_self rfl,nd.2.2.1.1⟩

theorem win_advance {l l' : Row} (win : Win w l l') (valid : Valid (w,l))
    (same : initial m z w = initial m z l) :
    Update m (advance m z w l) z w l l' := by
  have nd : (names l).Nodup := valid.2.nodup valid.1
  cases win with
  | pos diff =>
    obtain ⟨a,b⟩ := fresh nd
    exact positive diff same a b (List.nodup_cons.mp valid.1).1
  | neg diff =>
    obtain ⟨a,b⟩ := fresh nd
    exact negative diff same a b (List.nodup_cons.mp valid.1).1

theorem win_update {l l' : Row} (win : Win w l l') (valid : Valid (w,l))
    (same : initial m z w = initial m z l) :
    ∃ m', Update m m' z w l l' := ⟨_,win_advance win valid same⟩

end Qwe.Rauzy.Diagram
