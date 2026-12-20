import Qwe.PaperChordMinor
import Qwe.Marked

/-! A double occurrence word in traversal order, with the sign of
each visit giving its entry endpoint. The colors of its endpoints
are read along the closed walk. -/
namespace Qwe.Rauzy.PaperChord
open Chords
abbrev Ink := Nat → Bool → Bool

def first (p : Ink) (x : Cell) := p x.name x.sign
def last (p : Ink) (x : Cell) := p x.name (!x.sign)

def turn (x : Cell) : Cell := ⟨x.name,!x.sign,x.gap⟩
def backward (w : Row) : Row := w.reverse.map turn

def PathInk (p : Ink) (a : Bool) (w : Row) (b : Bool) : Prop :=
  match w with
  | [] => a=b
  | x::t => a = first p x ∧ PathInk p (last p x) t b

variable {n m i : Nat} {D : Chords.Diagram n} {w t : Row} {x y : Cell}
    {p q : Ink} {a b c : Bool} {z z' : Nat → Bool} {name : Fin n → Nat}

theorem join : PathInk p a (w ++ t) b ↔ ∃ c, PathInk p a w c ∧ PathInk p c t b := by
  induction w generalizing a with
  | nil => simp [PathInk]
  | cons x w ih =>
    simp only [List.cons_append,PathInk,ih]
    exact ⟨fun ⟨t,c,u,v⟩ => ⟨c,⟨t,u⟩,v⟩,fun ⟨c,⟨t,u⟩,v⟩ => ⟨t,c,u,v⟩⟩

theorem back : PathInk p a (backward w) b ↔ PathInk p b w a := by
  induction w generalizing b with
  | nil => simp [PathInk,backward,eq_comm]
  | cons x w ih =>
    have eq : backward (x::w) = backward w ++ [turn x] := by simp [backward]
    rw [eq,join]
    simp only [ih,PathInk,turn,first,last,Bool.not_not]
    grind

theorem end_unique (h : PathInk p a w b) (g : PathInk p a w c) : b = c := by
  induction w generalizing a with
  | nil => exact (show a = b from h).symm.trans g
  | cons x w ih => exact ih h.2 g.2

theorem change (h : PathInk p a w b) (eq : ∀ i ∈ names w, ∀ j, q i j = p i j) :
    PathInk q a w b := by
  induction w generalizing a with
  | nil => exact h
  | cons x w ih =>
    have e := eq x.name List.mem_cons_self
    rw [PathInk,first,last,e,e]
    exact ⟨h.1,ih h.2 (fun i m => eq i (List.mem_cons_of_mem _ m))⟩

/-- The two occurrences indexed by each chord, in their actual orientations. -/
structure Chart (D : Chords.Diagram n) (name : Fin n → Nat) (w : Row) : Prop where
  uniq : ∀ e f, name e = name f → e=f
  ends : ∀ e, ∃ x y, w[D.lo e]? = some x ∧ w[D.hi e]? = some y ∧
    x.name = name e ∧ y.name = name e ∧ D.same e = (x.sign == y.sign)
  all : ∀ i x, w[i]? = some x → ∃ e, D.hits e i

structure Recording (p : Ink) (w : Row) (z : Nat → Bool) (a : Bool) : Prop where
  read : ∀ i x, w[i]? = some x → z i = first p x ∧ z (i+1) = last p x
  rest : ∀ i, w.length ≤ i → z i = a

def scan (p : Ink) (w : Row) (a : Bool) (i : Nat) : Bool :=
  match w[i]? with
  | some x => first p x
  | none => a

theorem start (h : PathInk p a w b) : scan p w b 0 = a := by
  cases w with
  | nil => exact (show a = b from h).symm
  | cons => exact h.1.symm

theorem recorded (h : PathInk p a w b) : Recording p w (scan p w b) b := by
  refine ⟨?_,fun i le => by simp [scan,List.getElem?_eq_none le]⟩
  intro i x hit
  refine ⟨by simp [scan,hit],?_⟩
  induction w generalizing i a with
  | nil => simp at hit
  | cons y w ih =>
    cases i with
    | zero =>
      have ne : y=x := by simpa using hit
      subst y
      exact start h.2
    | succ i =>
      exact ih h.2 i (by simpa using hit)

theorem Recording.path (h : Recording p w z a) : PathInk p (z 0) w a := by
  induction w generalizing z with
  | nil => exact h.rest 0 (Nat.le_refl _)
  | cons x w ih =>
    obtain ⟨s,e⟩ := h.read 0 x rfl
    have r : Recording p w (fun i => z (i+1)) a := by
      refine ⟨fun i y m => h.read (i+1) y (by simpa using m),fun i le =>
        h.rest _ (Nat.succ_le_succ le)⟩
    exact ⟨s,e ▸ (ih r : PathInk p (z 1) w a)⟩

theorem Recording.eq_scan (h : Recording p w z a) : z = scan p w a := by
  funext i
  by_cases u : i < w.length
  · have e := List.getElem?_eq_getElem u
    exact (h.read _ _ e).1.trans (by simp [scan,e])
  · simp [scan,h.rest i (by omega),List.getElem?_eq_none (Nat.le_of_not_gt u)]

theorem Recording.agree (h : Recording p w z a) (g : Recording q w z a) :
    ∀ i ∈ names w, ∀ j, p i j = q i j := by
  intro i hi j
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hi
  obtain ⟨k,eq⟩ := List.mem_iff_get.mp hx
  have ix : w[k.val]? = some x := List.getElem?_eq_some_iff.mpr ⟨k.isLt,eq⟩
  obtain ⟨s,t⟩ := h.read _ _ ix
  obtain ⟨u,v⟩ := g.read _ _ ix
  rcases (show j = x.sign ∨ j = !x.sign by cases x.sign <;> cases j <;> simp)
    with rfl|rfl
  · exact s.symm.trans u
  · exact t.symm.trans v

namespace Chart
variable (chart : Chart D name w)
include chart

theorem occ (hit : w[i]? = some x) : ∃ e, name e = x.name ∧ D.hits e i := by
  obtain ⟨e,m⟩ := chart.all i x hit
  obtain ⟨u,v,g,k,eq,eq',_⟩ := chart.ends e
  refine ⟨e,?_,m⟩
  rcases m with rfl|rfl
  · rw [Option.some.inj (hit.symm.trans g),eq]
  · rw [Option.some.inj (hit.symm.trans k),eq']

theorem color (rec : Recording p w z a) : D.Coloring z := by
  constructor
  · intro i quiet
    have late : w.length ≤ i := by
      apply Nat.le_of_not_gt
      intro p
      obtain ⟨e,h⟩ := chart.all _ _ (List.getElem?_eq_getElem p)
      exact quiet e h
    rw [rec.rest _ late,rec.rest _ (by omega)]
  · intro e
    obtain ⟨u,v,g,k,eq,eq',b⟩ := chart.ends e
    obtain ⟨h0,h1⟩ := rec.read _ _ g
    obtain ⟨h2,h3⟩ := rec.read _ _ k
    rw [h0,h1,h2,h3,b]
    unfold first last
    rw [eq,eq']
    cases u.sign <;> cases v.sign <;> rfl

theorem restore (h : D.Coloring z) : ∃ p, Recording p w z (z 0) := by
  classical
  let val (e : Fin n) (b : Bool) :=
    if (w[D.lo e]?).any (fun x => x.sign == b) then z (D.lo e) else z (D.lo e + 1)
  let p : Ink := fun j b =>
    if m : ∃ e, name e = j then val (Classical.choose m) b else false
  have at_name (e : Fin n) (b : Bool) : p (name e) b = val e b := by
    have a : ∃ f, name f = name e := ⟨e,rfl⟩
    rw [show p (name e) b = val (Classical.choose a) b from dite_eq_left a,
      chart.uniq _ _ (Classical.choose_spec a)]
  refine ⟨p,?_,?_⟩
  · intro i x get
    obtain ⟨e,hit⟩ := chart.all i x get
    obtain ⟨u,v,g,k,eq,eq',b⟩ := chart.ends e
    rcases hit with rfl|rfl
    · rw [Option.some.inj (get.symm.trans g),first,last,eq,at_name,at_name]
      simp [val,g]
    · rw [Option.some.inj (get.symm.trans k),first,last,eq',at_name,at_name]
      have links := h.links e
      rw [b] at links
      simp only [val,g,Option.any_some]
      cases su : u.sign <;> cases sv : v.sign <;> simpa [su,sv] using links
  · intro i le
    have end' : ∀ e, D.hi e < i := by
      intro e
      obtain ⟨_,_,_,hh,_⟩ := chart.ends e
      obtain ⟨ne,_⟩ := List.getElem?_eq_some_iff.mp hh
      omega
    exact (congrFun (D.recover h) i).symm.trans (D.closes _ _ i end')

end Chart
end Qwe.Rauzy.PaperChord
