import Qwe.PromoteDefs

/-! §10.3. The tail of a row starts after the occurrence of the
opposite head. Lifting a path which clears both tails removes the
retained tail cells. Only the two final hidden blocks can remain. -/
namespace Qwe.Rauzy.Promote
open Select

def tails (s : State) :=
  (s.1.length - (U s (Y s) + 1)) + (s.2.length - (V s (X s) + 1))

variable {s t : State} {u w : Row} {i : Nat} {as : List Act} {d : Expansion}

private def slack (u : Row) (i : Nat) := u.length - ((names u).idxOf i + 1)

private theorem zero_row (nd : (names u).Nodup) (i : Nat) :
    slack u i = 0 ↔ ∀ j ∈ names u, (names u).idxOf j ≤ (names u).idxOf i := by
  have len : (names u).length = u.length := List.length_map _
  unfold slack
  constructor
  · intro h j hj
    have := List.idxOf_lt_length_of_mem hj
    omega
  · intro h
    by_cases le : u.length ≤ (names u).idxOf i + 1
    · exact Nat.sub_eq_zero_of_le le
    let k := (names u).idxOf i + 1
    have lt : k < (names u).length := by omega
    have mem := List.getElem_mem (l := names u) (n := k) lt
    have eq := nd.getElem_inj.mp (List.getElem_idxOf (List.idxOf_lt_length_of_mem mem))
    have := h _ mem
    omega

private theorem zero_clear (v : Valid s) : tails s = 0 ↔ Clear s := by
  change slack s.1 (Y s) + slack s.2 (X s) = 0 ↔ _
  rw [Nat.add_eq_zero_iff,zero_row v.1,zero_row (v.2.nodup v.1)]
  exact and_congr_right fun _ => ⟨fun h i hi => h i (v.2.mem_iff.mp hi),
    fun h i hi => h i (v.2.mem_iff.mpr hi)⟩

theorem zero_iff_clear (v : Proper s) : tails s = 0 ↔ Clear s := zero_clear v.1

theorem tails_bound (v : Proper s) : tails s ≤ 2*s.1.length := by
  have len : s.1.length = s.2.length := by simpa [names] using v.1.2.length_eq
  unfold tails
  omega

private def extra (d : Expansion) (u : Row) : Nat :=
  (u.getLast?.map fun c => (d.fill c.gap).hidden.length).getD 0

private theorem extra_append (d : Expansion) (u : Row) (x : Cell) (w : Row) :
    extra d (u ++ x::w) = extra d (x::w) := by
  induction u with
  | nil => rfl
  | cons y u ih =>
    rw [List.cons_append]
    have nonempty : u ++ x::w ≠ [] := by simp
    cases h : u ++ x::w with
    | nil => contradiction
    | cons z p =>
      rw [h] at ih
      exact ih

private theorem extra_end (d : Expansion) {x y : Cell} (eq : x.gap = y.gap) (w : Row) :
    extra d (x::w) = extra d (y::w) := by
  cases w with
  | nil => simp [extra,eq]
  | cons => rfl

private theorem extra_win (d : Expansion) {r : Row} (h : Win r u w) : extra d u = extra d w := by
  cases h with
  | @pos x y g r a b diff =>
    let z : Cell := ⟨x.name,x.sign,g⟩
    change extra d ((y::a) ++ z::b) = extra d (a ++ y::z::b)
    rw [extra_append,extra_append]
    rfl
  | @neg x y g r a b diff =>
    let z : Cell := ⟨x.name,!x.sign,g⟩
    let z' : Cell := ⟨x.name,!x.sign,Signed.bar y.gap⟩
    let y' : Cell := ⟨y.name,!y.sign,g⟩
    change extra d ((y::a) ++ z::b) = extra d (a ++ z'::y'::b)
    rw [extra_append,extra_append]
    exact extra_end (x := z) (y := y') d rfl b

private def outside (d : Expansion) (s : State) := extra d s.1 + extra d s.2

private theorem same_outside (d : Expansion) (p : Path s as t) : outside d s = outside d t := by
  induction p with
  | nil => rfl
  | cons h _ ih =>
    have step {s t : State} {b : Bool} (move : Turn s b t) : outside d s = outside d t := by
      cases move with
      | top w _ => exact congrArg (fun z => extra d _ + z) (extra_win d w)
      | bottom w _ => exact congrArg (fun z => z + extra d _) (extra_win d w)
    exact (step h.1).trans ih

private theorem extra_le (d : Expansion) (u : Row) :
    extra d u + u.length ≤ (expandRow d u).length := by
  induction u with
  | nil => exact Nat.le_refl _
  | cons x u ih =>
    rw [expandRow_cons,List.length_append,enlarge,List.length_cons,List.length_cons]
    cases u with
    | nil => simp [extra,expandRow]
    | cons y u =>
      have eq : extra d (x::y::u) = extra d (y::u) := rfl
      rw [eq]
      omega

private theorem suffix {a b : Row} {x : Cell} (nd : (names (a ++ x :: b)).Nodup) :
    slack (a ++ x :: b) x.name = b.length := by
  simp only [names,List.map_append,List.map_cons] at nd
  have fresh : x.name ∉ a.map Cell.name := fun h =>
    (List.nodup_append.mp nd).2.2 _ h _ List.mem_cons_self rfl
  simp only [slack,names,List.map_append,List.map_cons,List.idxOf_append,ite_eq_right fresh,
    List.idxOf_cons_self,List.length_map,List.length_append,List.length_cons]
  omega

private theorem slack_lift (h : i ∈ names u) (nd : (names u).Nodup)
    (big : (names (expandRow d u)).Nodup) :
    extra d u + slack u i ≤ slack (expandRow d u) i ∧
      (slack u i = 0 → slack (expandRow d u) i = extra d u) := by
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp h
  obtain ⟨a,b,rfl⟩ := List.mem_iff_append.mp hx
  have expanded : expandRow d (a ++ x::b) =
      expandRow d a ++ ⟨x.name,x.sign,(d.fill x.gap).first⟩ ::
      ((d.fill x.gap).hidden ++ expandRow d b) := by
    rw [expandRow_append,expandRow_cons,enlarge,List.cons_append]
  rw [expanded] at big ⊢
  have eq : slack (expandRow d a ++ ⟨x.name,x.sign,(d.fill x.gap).first⟩ ::
      ((d.fill x.gap).hidden ++ expandRow d b)) x.name =
      ((d.fill x.gap).hidden ++ expandRow d b).length := suffix big
  rw [eq,suffix nd,extra_append,List.length_append]
  cases b with
  | nil => simp [extra,expandRow]
  | cons y b =>
    have bound := extra_le d (y::b)
    have eq : extra d (x::y::b) = extra d (y::b) := rfl
    rw [eq]
    simp only [List.length_cons] at bound ⊢
    omega

private theorem same_head (d : Expansion) (u : Row) :
    (names (expandRow d u)).headD 0 = (names u).headD 0 := by
  cases u <;> rfl

private theorem estimate (v : Valid s) (ds : Distinct s) (big : Valid (expandState d s)) :
    outside d s + tails s ≤ tails (expandState d s) ∧
      (tails s = 0 → tails (expandState d s) = outside d s) := by
  have mx : X s ∈ names s.1 ∧ Y s ∈ names s.2 := by
    obtain ⟨x,y,u,w,ex,ey,_⟩ := ds
    change names s.1 = _ at ex
    change names s.2 = _ at ey
    simp [X,Y,ex,ey]
  obtain ⟨a,b⟩ := slack_lift (d := d) (u := s.1) (v.2.mem_iff.mpr mx.2) v.1 big.1
  obtain ⟨c,e⟩ := slack_lift (d := d) (u := s.2) (v.2.mem_iff.mp mx.1)
    (v.2.nodup v.1) (big.2.nodup big.1)
  have eq : tails (expandState d s) =
      slack (expandRow d s.1) (Y s) + slack (expandRow d s.2) (X s) := by
    simp only [tails,U,V,X,Y,expandState,same_head,slack]
  rw [eq]
  change (extra d s.1 + extra d s.2) + (slack s.1 (Y s) + slack s.2 (X s)) ≤ _ ∧
    (slack s.1 (Y s) + slack s.2 (X s) = 0 → _ = extra d s.1 + extra d s.2)
  omega

theorem tails_lift (v : Proper s) (big : Valid (expandState d s)) (p : Path s as t)
    (c : Clear t) :
    tails (expandState d t) + tails s ≤ tails (expandState d s) := by
  obtain ⟨_,q,_⟩ := p.lift d big
  have vt := p.valid v.1
  have done := (estimate vt (p.distinct v.2.1) (q.valid big)).2 ((zero_clear vt).mpr c)
  rw [done,←same_outside d p]
  exact (estimate v.1 v.2.1 big).1

end Qwe.Rauzy.Promote
