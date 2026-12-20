import Qwe.ReturnFailure

/-! Positive partial rotations to put either row in standard form. A
cut at the next active head, not a cut inside a string of negatives,
will preserve the marked intervals. -/
namespace Qwe.Rauzy.Return
open Select
variable {s t : State} {d : Bool} {x i j k : Nat}

theorem head_mem (h : Proper s) (d : Bool) : Mem s (head s d) := by
  cases d
  · exact x_mem h
  · exact y_mem h

theorem head_zero (s : State) (d : Bool) : pos s d (head s d) = 0 := by
  unfold pos head
  cases row s d <;> simp

theorem head_eq (h : Proper s) (mi : Mem s i) (hz : pos s d i = 0) : i = head s d :=
  Classical.byContradiction fun ne =>
    different h.1 d mi (head_mem h d) ne (hz.trans (head_zero s d).symm)

theorem mixed (h : Proper s) (d : Bool) : head s d ≠ head s (!d) := by
  cases d
  · exact xy h
  · exact (xy h).symm

structure Cut (s t : State) (d : Bool) (k x : Nat) : Prop where
  wt : Proper t
  go : Plus.ExactCost 1 s t
  back : Plus.ExactCost 1 t s
  hk : Active s k
  hx : Active s x
  fixed : row s (!d) = row t (!d)
  top : head s (!d) = x
  cut : head t d = k
  low : pos s d k < pos s d x
  formula : ∀ i, pos t d i =
    if pos s d i < pos s d k then pos s d i + (pos s d x - pos s d k)
    else if pos s d i < pos s d x then pos s d i - pos s d k else pos s d i

private theorem rotate_index {a b c : List Nat}
    (nd : (a ++ b ++ c).Nodup) :
    (b ++ a ++ c).idxOf i =
      if (a ++ b ++ c).idxOf i < a.length then (a ++ b ++ c).idxOf i + b.length
      else if (a ++ b ++ c).idxOf i < a.length+b.length then
        (a ++ b ++ c).idxOf i - a.length else (a ++ b ++ c).idxOf i := by
  by_cases ha : i ∈ a
  · have hb : i ∉ b := fun m => (List.nodup_append.mp
      (List.nodup_append.mp nd).1).2.2 _ ha _ m rfl
    have lt := List.idxOf_lt_length_of_mem ha
    simp [List.idxOf_append,ha,hb,lt]
  by_cases hb : i ∈ b
  · have lt := List.idxOf_lt_length_of_mem hb
    simp [List.idxOf_append,ha,hb]
    split <;> first | omega | split <;> omega
  simp [List.idxOf_append,ha,hb]
  split <;> first | omega | split <;> omega

private theorem shift {u v : Row} (nd : (names v).Nodup)
    (nu : u ≠ []) (hx : (names u).headD 0 = x) (mx : x ∈ names v)
    (same : signAt u x = signAt v x) (early : (names v).idxOf k < (names v).idxOf x) :
    ∃ w r z, Plus.Trace u v r u w ∧ Plus.Trace u w z u v ∧
      Plus.Solid r ∧ Plus.Solid z ∧ (names w).headD 0 = k ∧
      ∀ i, (names w).idxOf i =
        if (names v).idxOf i < (names v).idxOf k then
          (names v).idxOf i + ((names v).idxOf x - (names v).idxOf k)
        else if (names v).idxOf i < (names v).idxOf x then
          (names v).idxOf i - (names v).idxOf k else (names v).idxOf i := by
  obtain ⟨e,mem,rfl⟩ := List.mem_map.mp mx
  obtain ⟨p,c,rfl⟩ := List.append_of_mem mem
  have free := (List.nodup_append.mp (show (names p ++ e.name::names c).Nodup by
    simpa [names] using nd)).2.2
  have no : e.name ∉ names p := fun h => free _ h _ List.mem_cons_self rfl
  have ix : (names (p ++ e::c)).idxOf e.name = p.length := by
    simp [show names (p ++ e::c) = names p ++ e.name::names c by simp [names],
      List.idxOf_append,no,show (names p).length = p.length by simp [names]]
  have mk : k ∈ names p := by
    apply List.idxOf_lt_length_iff.mp
    rw [ix] at early
    by_cases h : k ∈ names p
    · exact List.idxOf_lt_length_of_mem h
    rw [show names (p ++ e::c) = names p ++ e.name::names c by simp [names],
      List.idxOf_append,ite_eq_right h,show (names p).length = p.length by simp [names]] at early
    omega
  obtain ⟨z,zm,rfl⟩ := List.mem_map.mp mk
  obtain ⟨a,b,eq⟩ := List.append_of_mem zm
  subst p
  have f (i : Cell) (m : i ∈ a ++ z::b) : e.name ≠ i.name :=
    (free _ (List.mem_map_of_mem m) _ List.mem_cons_self).symm
  have fresh : z.name ∉ names a := fun h => (List.nodup_append.mp (List.nodup_append.mp
    (show (names a ++ z.name::names b ++ e.name::names c).Nodup by simpa [names] using nd)).1).2.2
    _ h _ List.mem_cons_self rfl
  have ik : (names ((a ++ z::b) ++ e::c)).idxOf z.name = a.length := by
    rw [show names ((a ++ z::b) ++ e::c) = names a ++ z.name::(names b ++ e.name::names c)
      by simp [names]]
    simp [List.idxOf_append,fresh,show (names a).length = a.length by simp [names]]
  -- The winning row is nonempty in the application.
  cases u with
  | nil => contradiction
  | cons h u =>
    have key : e.name = h.name := hx.symm
    have sg : e.sign = h.sign := by
      have left := signAt_mem (x := e) nd (by simp)
      have eq := same.trans left
      rw [key,signAt_cons,ite_eq_left rfl] at eq
      exact eq.symm
    have one := Plus.lift_block (u := u) (a := z::b) (t := c) key sg (p := a)
      (fun i m => key ▸ f i (List.mem_append_left _ m))
    have two := Plus.lift_block (u := u) (a := a) (t := c) key sg (p := z::b)
      (fun i m => key ▸ f i (List.mem_append_right _ m))
    refine ⟨_,_,_,one,two,⟨false,fun _ m => (List.mem_replicate.mp m).2⟩,
      ⟨false,fun _ m => (List.mem_replicate.mp m).2⟩,rfl,?_⟩
    intro i
    rw [ix,ik]
    have nd' : (names a ++ names (z::b) ++ names (e::c)).Nodup := by simpa [names] using nd
    have eq := rotate_index (i := i) nd'
    simpa [names,Nat.add_comm a.length] using eq


private theorem rotated_solid {ds : List Bool} (h : Plus.Solid ds) : Plus.Solid (ds.map Bool.not) := by
  obtain ⟨b,hb⟩ := h
  refine ⟨!b,fun j hj => ?_⟩
  obtain ⟨u,m,rfl⟩ := List.mem_map.mp hj
  exact congrArg Bool.not (hb _ m)

theorem proper_of_cost {k : Nat} (h : Proper s)
    (go : Plus.ExactCost k s t) (back : Plus.ExactCost k t s) : Proper t := by
  obtain ⟨_,p,_⟩ := go
  obtain ⟨_,q,_⟩ := back
  exact ⟨p.valid h.1,p.distinct h.2.1,q.irred (p.valid h.1) h.2.2⟩

theorem rotate (p : Proper s) (hk : Active s k) (hx : Active s x)
    (headx : head s (!d) = x) (lt : pos s d k < pos s d x) : ∃ t, Cut s t d k x := by
  obtain ⟨mx,posx⟩ := hx.positive p.1
  have same : signAt s.1 x = signAt s.2 x := by
    simpa [Negative.negative,forget,strip] using posx
  have top : s.1 ≠ [] := fun e => by rw [e] at mx; contradiction
  have bot : s.2 ≠ [] := fun e => by have h := p.1.2.mem_iff.mp mx; rw [e] at h; contradiction
  cases d
  · obtain ⟨w,_,_,f,g,a,b,hd,form⟩ := shift p.1.1 bot headx mx same.symm lt
    have go := f.swap.single p.1 (rotated_solid a)
    have back := g.swap.single (f.swap.valid p.1) (rotated_solid b)
    exact ⟨_,proper_of_cost p go back,go,back,hk,hx,rfl,headx,hd,lt,form⟩
  · obtain ⟨w,_,_,f,g,a,b,hd,form⟩ :=
      shift (p.1.2.nodup p.1.1) top headx (p.1.2.mem_iff.mp mx) same lt
    have go := f.single p.1 a
    have back := g.single (f.valid p.1) b
    exact ⟨_,proper_of_cost p go back,go,back,hk,hx,rfl,headx,hd,lt,form⟩

namespace Cut

variable (h : Cut s t d k x)
include h

theorem mem : Mem s i ↔ Mem t i := by
  obtain ⟨_,p,_⟩ := h.go
  exact p.order.1.mem_iff

theorem active (p : Proper s) : Active s i ↔ Active t i := by
  obtain ⟨_,q,a,_⟩ := h.go
  exact (q.active p.1 a _).symm

theorem negative (p : Proper s) : Neg s i ↔ Neg t i := by
  have aux {w z : State} {as : List Act} (path : Path w as z) (ok : Valid w) (o : OnlyS as) :
      Neg w i ↔ Neg z i := by
    induction path with
    | nil => rfl
    | @cons s t u a bs m path ih =>
      rw [←ih (m.valid ok) (fun i h => o i (List.mem_cons_of_mem _ h))]
      by_cases h : i = a.2.loser
      · rw [h,Select.Neg,Select.Neg,(flags m ok).2.2.1,(flags m ok).2.2.2,
          o a List.mem_cons_self]
        simp
      · rw [Select.Neg,Select.Neg,(m.forget ok).untouched h]
  obtain ⟨_,q,a,_⟩ := h.go
  exact aux q p.1 a

theorem stable (i) : pos t (!d) i = pos s (!d) i := by rw [pos,pos,h.fixed]

theorem same : head t (!d) = x := by rw [head,←h.fixed]; exact h.top

theorem equal (i) (le : pos s d x ≤ pos s d i) : pos t d i = pos s d i := by
  have := h.low
  rw [h.formula,ite_eq_right (by omega),ite_eq_right (by omega)]

theorem hit : pos t d x = pos s d x := h.equal _ (Nat.le_refl _)

theorem within (i) (lt : pos s d i < pos s d x) : pos t d i < pos t d x := by
  rw [h.hit,h.formula]
  have := h.low
  split <;> first | omega | split <;> omega

theorem inner (p : Proper s) (b : Bool) : Inner s b i ↔ Inner t b i := by
  rcases nondist d b with rfl|rfl
  · by_cases loc : pos s b i < pos s b x
    · exact iff_of_true ⟨x,h.hx,loc⟩ ⟨x,(h.active p).mp h.hx,h.within i loc⟩
    have eq := h.equal i (Nat.le_of_not_gt loc)
    constructor
    · rintro ⟨j,a,lt⟩
      exact ⟨j,(h.active p).mp a,by rw [eq,h.equal j (by omega)]; exact lt⟩
    · rintro ⟨j,a,lt⟩
      refine ⟨j,(h.active p).mpr a,?_⟩
      by_cases z : pos s b j < pos s b x
      · have hh := h.within j z; rw [h.hit] at hh; omega
      · rw [eq,h.equal j (Nat.le_of_not_gt z)] at lt; exact lt
  · unfold Inner
    simp only [h.active p,h.stable]

end Cut

end Qwe.Rauzy.Return
