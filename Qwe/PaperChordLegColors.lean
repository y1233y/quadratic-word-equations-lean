import Qwe.PaperChordTour

/-! The color at a retained point is the color carried along the
expanded circuit when it gets there. Distinct surviving points are
visited once. Either visit to a deleted pair reads the same two pins. -/
namespace Qwe.Rauzy.PaperChord.Tour
open Diagram Marked Inversion
variable {m : Place} {x y : Point} {l : Tour} {c d : Color} {p q : Ink} {a b : Bool}

def onPins (m : Place) (c : Color) : Ink := fun i j => c (m i j)

def Routes (p : Ink) (c : Color) (a : Bool) : Tour → Bool → Prop
  | [], b => a = b
  | g::l, b => PathInk p a g.upper (c g.mid) ∧ PathInk p (c g.mid) g.lower (c g.stop) ∧
     Routes p c (c g.stop) l b

private theorem append {u v : List Arc} :
    EqualGaps c (u ++ v) ↔ EqualGaps c u ∧ EqualGaps c v := by
  simp [EqualGaps,List.mem_append,or_imp,forall_and]

private theorem line (m : Place) (c : Color) (x y : Point) (w : Row) :
    EqualGaps c (joinPins m x y w) ↔ PathInk (onPins m c) (c x) w (c y) := by
  have one (u v : Point) : EqualGaps c (both u v []) ↔ c u = c v := by
    simp [EqualGaps,both,eq_comm]
  induction w generalizing x with
  | nil => exact one x y
  | cons z w ih =>
    rw [joinPins,append,one]
    exact and_congr Iff.rfl (ih _)

theorem routes :
    EqualGaps c (tops m x l) ∧ EqualGaps c (bottoms m l) ↔
    Routes (onPins m c) c (c x) l (c (finish x l)) := by
  induction l generalizing x with
  | nil => simp [tops,bottoms,EqualGaps,Routes,finish]
  | cons g l ih =>
    rw [tops,bottoms,append,append,line,line,Routes,finish,←ih]
    exact ⟨fun h => ⟨h.1.1,h.2.1,h.1.2,h.2.2⟩,fun h => ⟨⟨h.1,h.2.2.1⟩,h.2.1,h.2.2.2⟩⟩

namespace Routes
theorem path (h : Routes p c a l b) : PathInk p a (word l) b := by
  induction l generalizing a with
  | nil => exact h
  | cons g l ih => exact join.mpr ⟨_,h.1,join.mpr ⟨_,h.2.1,ih h.2.2⟩⟩

theorem end_value (h : Routes p c a l b) (ne : l ≠ []) (x : Point) :
    c (finish x l) = b := by
  induction l generalizing a x with
  | nil => contradiction
  | cons g l ih =>
    cases l with
    | nil => exact h.2.2
    | cons => exact ih h.2.2 (by simp) g.stop

theorem transfer (h : Routes p c a l b)
    (mark : ∀ x ∈ marks l, d x = c x)
    (pin : ∀ i ∈ names (word l), ∀ j, q i j = p i j) : Routes q d a l b := by
  induction l generalizing a with
  | nil => exact h
  | cons g l ih =>
    rw [Routes,mark g.mid (by simp [marks]),mark g.stop (by simp [marks])]
    have e : names (word (g::l)) = names g.upper ++ (names g.lower ++ names (word l)) := by
      simp [word,names]
    rw [e] at pin
    exact ⟨change h.1 (fun i hi => pin _ (by simp [hi])),
      change h.2.1 (fun i hi => pin _ (by simp [hi])),
      ih h.2.2 (fun x m => mark _ (by simp [marks,m])) (fun i hi => pin _ (by simp [hi]))⟩

theorem determine (h : Routes p c a l b) (k : Routes p d a l b) :
    ∀ x ∈ marks l, c x = d x := by
  induction l generalizing a with
  | nil => simp [marks]
  | cons g l ih =>
    have m := end_unique h.1 k.1
    have e := end_unique (m ▸ h.2.1 : PathInk p (d g.mid) g.lower (c g.stop)) k.2.1
    intro x hx
    rcases List.mem_cons.mp hx with rfl|hx
    · exact m
    rcases List.mem_cons.mp hx with rfl|hx
    · exact e
    exact ih (e ▸ h.2.2 : Routes p c (d g.stop) l b) k.2.2 x hx

theorem fill (h : PathInk p a (word l) b) (nd : (marks l).Nodup) :
    ∃ c, Routes p c a l b := by
  induction l generalizing a with
  | nil => exact ⟨fun _ => false,h⟩
  | cons g l ih =>
    obtain ⟨u,top,t⟩ := join.mp h
    obtain ⟨v,bot,r⟩ := join.mp t
    obtain ⟨m,n⟩ := List.nodup_cons.mp nd
    obtain ⟨e,dn⟩ := List.nodup_cons.mp n
    obtain ⟨c,k⟩ := ih r dn
    let d : Color := fun x => if x = g.mid then u else if x = g.stop then v else c x
    have mm : g.stop ≠ g.mid := by simp at m; exact Ne.symm m.1
    have dm : d g.mid = u := by simp [d]
    have de : d g.stop = v := by simp [d,mm]
    refine ⟨d,?_⟩
    rw [Routes,dm,de]
    refine ⟨top,bot,k.transfer ?_ (by simp)⟩
    intro x hx
    have a : x ≠ g.mid := by rintro rfl; exact m (List.mem_cons_of_mem _ hx)
    have b : x ≠ g.stop := by rintro rfl; exact e hx
    simp [d,a,b]
end Routes

private theorem fill_pins {ns : List Nat} (p : Ink) (c : Color)
    (nd : (pins m ns).Nodup) :
    ∃ d : Color, (∀ x ∉ pins m ns, d x = c x) ∧ ∀ i ∈ ns, ∀ j, d (m i j) = p i j := by
  induction ns with
  | nil => exact ⟨c,by simp⟩
  | cons i ns ih =>
    change (m i false :: m i true :: pins m ns).Nodup at nd
    obtain ⟨no,h⟩ := List.nodup_cons.mp nd
    obtain ⟨no',h⟩ := List.nodup_cons.mp h
    obtain ⟨d,eq,agree⟩ := ih h
    let z : Color := fun x =>
      if x = m i false then p i false else if x = m i true then p i true else d x
    refine ⟨z,?_,?_⟩
    · intro x hx
      change x ∉ m i false :: m i true :: pins m ns at hx
      simp only [List.mem_cons,not_or] at hx
      simp [z,hx.1,hx.2.1,eq x hx.2.2]
    · intro t ht b
      rcases List.mem_cons.mp ht with rfl|hit
      · have ne : m t true ≠ m t false := by simp at no; exact Ne.symm no.1
        cases b <;> simp [z,ne]
      have a : m t b ≠ m i false := fun e => no
        (List.mem_cons_of_mem _ (pin_mem.mpr ⟨_,hit,b,e.symm⟩))
      have b' : m t b ≠ m i true := fun e => no' (pin_mem.mpr ⟨_,hit,b,e.symm⟩)
      simp [z,a,b',agree _ hit]

theorem Closed.extend (h : Closed m x l) (path : PathInk p a (word l) a) :
    ∃ c : Color, EqualGaps c (tops m x l) ∧ EqualGaps c (bottoms m l) ∧
      c x = a ∧ ∀ i ∈ up l, ∀ j, c (m i j) = p i j := by
  obtain ⟨nd,dn,no⟩ := List.nodup_append.mp h.distinct
  obtain ⟨c,walk⟩ := Routes.fill path nd
  obtain ⟨d,ext,agree⟩ := fill_pins p c dn
  have t : Routes (onPins m d) d a l a :=
    walk.transfer (fun i hi => ext _ (fun e => no i hi i e rfl))
      (fun i hi => agree i (h.mem.mp hi))
  have rt : d x = a := by simpa only [h.cycle] using t.end_value h.nonempty x
  have r := (routes (m := m) (c := d) (x := x) (l := l)).mpr (by rw [h.cycle,rt]; exact t)
  exact ⟨d,r.1,r.2,rt,agree⟩

end Qwe.Rauzy.PaperChord.Tour
