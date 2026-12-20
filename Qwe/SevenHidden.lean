import Qwe.SevenTree
import Qwe.InvColorPins
import Qwe.RootEdge

/-! §9. In a proper projection hidden names lie behind both heads.
Their pins therefore occur among the distinct sources of each matching.
If both tails are clear, the two neighbours of the root are retained. -/
namespace Qwe.Rauzy.Seven
open Diagram Select Inversion

variable {s t : State} {F : Frame} {m : Place} {e i : Nat} {b a : Bool}

theorem Hidden.other (h : Hidden s t e) (v : Proper s) (p : Marked.Projects s t)
    (w : Proper t) : Other s e := by
  have ex := p.embedding v w
  refine ⟨h.1,fun eq => h.2 ?_,fun eq => h.2 ?_⟩
  · rw [eq,ex.x]
    exact x_mem w
  · rw [eq,ex.y]
    exact y_mem w

theorem Hidden.points (h : Hidden s t e) (v : Proper s) (d : Displays F m s)
    (r : Regular F) (b : Bool) : m e b ∈ F.points :=
  pin_points d r v e h.1 b

private theorem mem_pin {u : Row} (hi : i ∈ names u) (b : Bool) : (i,b) ∈ pins u := by
  obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hi
  refine List.mem_flatMap.mpr ⟨c,hc,?_⟩
  cases c.sign <;> cases b <;> simp

private theorem tail_pins {u : Row} {z : Point}
    (nd : ((gaps m z u).map Prod.fst).Nodup)
    (he : e ∈ names u) (ne : e ≠ (names u).headD 0) (b : Bool) :
    m e b ≠ z ∧ ∀ {i}, i ∈ names u → i ≠ (names u).headD 0 →
      ∀ {a}, m e b = m i a → e = i ∧ b = a := by
  cases u with
  | nil => contradiction
  | cons x u =>
    have eq : (exit m x :: ends m u) ++ [z] = (gaps m z (x::u)).map Prod.fst :=
      (List.cons.inj (sources m z (x::u))).2
    rw [←eq,List.nodup_append] at nd
    have he' : e ∈ names u := (List.mem_cons.mp he).resolve_left ne
    refine ⟨nd.2.2 _ (List.mem_cons_of_mem _ (ends_pin m b he')) _ List.mem_cons_self,?_⟩
    intro i hi ni a same
    have hi' : i ∈ names u := (List.mem_cons.mp hi).resolve_left ni
    let f := fun p : Pin => m p.1 p.2
    have uniq : ((pins u).map f).Nodup := (List.nodup_cons.mp nd.1).2
    obtain ⟨j,hj,ej⟩ := List.mem_iff_getElem.mp (mem_pin he' b)
    obtain ⟨k,hk,ek⟩ := List.mem_iff_getElem.mp (mem_pin hi' a)
    have sameIdx : j = k := by
      apply (uniq.getElem_inj (i := j) (j := k) (hi := by simpa) (hj := by simpa)).mp
      rw [List.getElem_map,List.getElem_map,ej,ek]
      exact same
    subst k
    exact Prod.mk.inj (ej.symm.trans ek)

theorem Hidden.pin_inj (h : Hidden s t e) (v : Proper s) (p : Marked.Projects s t)
    (w : Proper t) (d : Displays F m s) (r : Regular F) (hi : i ∈ names s.1)
    (eq : m e b = m i a) : e = i ∧ b = a := by
  have o := h.other v p w
  by_cases x : i = X s
  · have y : i ≠ Y s := x.symm ▸ xy v
    exact (tail_pins ((d.bottom.map Prod.fst).symm.nodup r.bottom)
      (v.1.2.mem_iff.mp h.1) o.2.2 b).2 (v.1.2.mem_iff.mp hi) y eq
  · exact (tail_pins ((d.top.map Prod.fst).symm.nodup r.top) h.1 o.2.1 b).2 hi x eq

theorem Hidden.distinct (h : Hidden s t e) (v : Proper s) (p : Marked.Projects s t)
    (w : Proper t) (d : Displays F m s) (r : Regular F) : m e true ≠ m e false :=
  fun eq => (by decide : true ≠ false) (h.pin_inj v p w d r h.1 eq).2

theorem Hidden.disjoint (h : Hidden s t e) (v : Proper s) (p : Marked.Projects s t)
    (w : Proper t) (d : Displays F m s) (r : Regular F) (f : Hidden s t i)
    (ne : e ≠ i) (b a : Bool) : m e b ≠ m i a :=
  fun eq => ne (h.pin_inj v p w d r f.1 eq).1

theorem Hidden.retained (h : Hidden s t e) (v : Proper s) (p : Marked.Projects s t)
    (w : Proper t) (d : Displays F m s) (r : Regular F)
    (hi : i ∈ names t.1) (b a : Bool) : m e b ≠ m i a := by
  intro eq
  have mem : i ∈ names s.1 := (p.embedding v w).mem hi
  exact h.2 ((h.pin_inj v p w d r mem eq).1.symm ▸ hi)

theorem retained_pin (d : Displays F m s) {x : Point} (hx : x ∈ F.points)
    (ne : x ≠ F.root) (h : ∀ i, Hidden s t i → ∀ b, m i b ≠ x) :
    ∃ i ∈ names t.1, ∃ b, x = m i b := by
  obtain ⟨i,hi,b,eq⟩ := (point_cases d hx).resolve_left ne
  by_cases ht : i ∈ names t.1
  · exact ⟨i,ht,b,eq⟩
  · exact False.elim (h i ⟨hi,ht⟩ b eq.symm)

private theorem last_name {u : Row} (nd : (names u).Nodup) (hi : i ∈ names u)
    (h : ∀ j ∈ names u, (names u).idxOf j ≤ (names u).idxOf i) :
    ∃ (l : Row) (x : Cell), u = l ++ [x] ∧ x.name = i := by
  have ne : u ≠ [] := by rintro rfl; contradiction
  let l := u.dropLast
  let x := u.getLast ne
  have eq : u = l ++ [x] := (List.dropLast_concat_getLast ne).symm
  have split : names u = names l ++ [x.name] := by
    exact (congrArg names eq).trans (List.map_append ..)
  rw [split] at hi nd h
  refine ⟨l,x,eq,?_⟩
  have miss : x.name ∉ names l := fun m =>
    (List.nodup_append.mp nd).2.2 _ m _ List.mem_cons_self rfl
  rcases List.mem_append.mp hi with mem|last
  · have le := h x.name (List.mem_append_right _ List.mem_cons_self)
    simp only [List.idxOf_append,ite_eq_right miss,List.idxOf_cons_self,Nat.zero_add,ite_eq_left mem] at le
    exact False.elim (Nat.not_le.mpr (List.idxOf_lt_length_of_mem mem) le)
  · exact (List.mem_singleton.mp last).symm

theorem Hidden.avoid (h : Hidden s t e) (v : Proper s) (p : Marked.Projects s t)
    (w : Proper t) (d : Displays F m s) (r : Regular F) (c : Promote.Clear s) (b : Bool) :
    m e b ≠ F.root ∧ m e b ≠ T F F.root ∧ m e b ≠ B F F.root := by
  have o := h.other v p w
  refine ⟨(tail_pins ((d.top.map Prod.fst).symm.nodup r.top) h.1 o.2.1 b).1,?_,?_⟩
  · obtain ⟨l,x,eq,last⟩ := last_name v.1.1 (y_mem v) c.1
    have top : T F F.root = exit m x := exit_root (w := l) d r false eq
    rw [top,exit,last]
    exact fun same => o.2.2 (h.pin_inj v p w d r (y_mem v) same).1
  · obtain ⟨l,x,eq,last⟩ := last_name (v.1.2.nodup v.1.1)
      (v.1.2.mem_iff.mp (x_mem v)) (fun j hj => c.2 j (v.1.2.mem_iff.mpr hj))
    have bot : B F F.root = exit m x := exit_root (w := l) d r true eq
    rw [bot,exit,last]
    exact fun same => o.2.1 (h.pin_inj v p w d r (x_mem v) same).1

end Qwe.Rauzy.Seven
