import Qwe.InvColorTone

/-! Reading a path in one row. A coloring with given jumps is exactly
the prefix sum assignment if successive variable pins joined by gaps
receive the same color. -/
namespace Qwe.Rauzy.Inversion
open Diagram

abbrev Color := Point → Bool
def jump (m : Place) (c : Color) : Bits := fun i => c (m i false) ^^ c (m i true)
def EqualGaps (c : Color) (l : List Arc) : Prop :=
  ∀ e ∈ l, c e.1 = c e.2.1

structure Reads (m : Place) (z : Point) (c : Color) (u : Row) (x : Bits) (a : Bool) : Prop where
  stop : c z = (a ^^ Chords.parity (names u) x)
  pin : ∀ i ∈ names u, ∀ b, c (m i b) = tone u x a i b

variable {m : Place} {z : Point} {c : Color} {u : Row} {a : Bool} {x : Bits}
  {w : Cell} {s : State} {F : Frame}

theorem EqualGaps.head (h : EqualGaps c (gaps m z (w::u))) :
    c (exit m w) = c (initial m z u) := h _ List.mem_cons_self

theorem EqualGaps.tail (h : EqualGaps c (gaps m z (w::u))) : EqualGaps c (gaps m z u) :=
  fun _ mem => h _ (List.mem_append_right _ mem)

theorem EqualGaps.cons (e : c (exit m w) = c (initial m z u)) (h : EqualGaps c (gaps m z u)) :
    EqualGaps c (gaps m z (w::u)) := by
  intro p hp
  rcases List.mem_append.mp hp with edge|tail
  · simp only [both,List.mem_cons,List.not_mem_nil,or_false] at edge
    rcases edge with rfl|rfl
    · exact e
    · exact e.symm
  · exact h _ tail

theorem EqualGaps.read (h : EqualGaps c (gaps m z u)) (nd : (names u).Nodup)
    (first : c (initial m z u) = a) : Reads m z c u (jump m c) a := by
  induction u generalizing a with
  | nil => exact ⟨by simpa [Chords.parity,names,initial] using first,by simp [names]⟩
  | cons w u ih =>
    have start : c (entry m w) = a := first
    have finish : c (exit m w) = (a ^^ jump m c w.name) := by
      rw [←start,entry,exit,jump]
      have fall : ∀ p q : Bool, (q ^^ (p ^^ q)) = p := by decide
      have rise : ∀ p q : Bool, (p ^^ (p ^^ q)) = q := by decide
      cases w.sign
      · exact (rise ..).symm
      · exact (fall ..).symm
    have next := ih h.tail (List.nodup_cons.mp nd).2 (h.head.symm.trans finish)
    constructor
    · rw [next.stop,Bool.xor_assoc]; rfl
    · intro i hi b
      rcases List.mem_cons.mp hi with rfl|mem
      · by_cases same : b = w.sign
        · rw [same,tone_head]; exact start
        · have flip : b = !w.sign := (by decide : ∀ d e : Bool, d ≠ e → d = !e) _ _ same
          rw [flip,tone_exit]; exact finish
      · rw [tone_tail nd mem]; exact next.pin _ mem b

theorem Reads.start (h : Reads m z c u x a) : c (initial m z u) = a := by
  cases u with
  | nil => simpa [names,Chords.parity,initial] using h.stop
  | cons w u => exact (h.pin w.name List.mem_cons_self w.sign).trans (tone_head ..)

theorem Reads.tail (h : Reads m z c (w::u) x a) (nd : (names (w::u)).Nodup) :
    Reads m z c u x (a ^^ x w.name) := by
  refine ⟨?_,?_⟩
  · rw [h.stop,Bool.xor_assoc]; rfl
  · intro i hi b
    rw [←tone_tail nd hi]
    exact h.pin _ (List.mem_cons_of_mem _ hi) _

theorem Reads.equal (h : Reads m z c u x a) (nd : (names u).Nodup) :
    EqualGaps c (gaps m z u) := by
  induction u generalizing a with
  | nil => exact fun _ he => False.elim (List.not_mem_nil he)
  | cons w u ih =>
    have next := h.tail nd
    apply EqualGaps.cons _ (ih next (List.nodup_cons.mp nd).2)
    exact (h.pin w.name List.mem_cons_self (!w.sign)).trans
      ((tone_exit ..).trans next.start.symm)

theorem Reads.jump_eq (h : Reads m z c u x a) (i : Nat) (hi : i ∈ names u) :
    jump m c i = x i := by
  rw [jump,h.pin i hi,h.pin i hi,tone,tone]
  have e : ∀ a b p q : Bool,
      (((a ^^ p) ^^ ((b != false) && q)) ^^ ((a ^^ p) ^^ ((b != true) && q))) = q := by
    decide
  exact e ..

theorem Reads.bottom (h : Reads m z c s.1 x a) (v : Valid s)
    (k : Kernel (mat s) (names s.1) x) : Reads m z c s.2 x a := by
  constructor
  · rw [h.stop,Chords.parity_perm v.2]
  · intro i hi b
    have mem := v.2.mem_iff.mpr hi
    exact (h.pin _ mem _).trans ((tone_iff v mem a b x).mp (k _ mem))

theorem EqualGaps.kernel (d : Displays F m s) (v : Valid s)
    (ht : EqualGaps c F.top) (hb : EqualGaps c F.bottom) :
    Kernel (mat s) (names s.1) (jump m c) := by
  have t : EqualGaps c (gaps m F.root s.1) := fun _ h => ht _ (d.top.mem_iff.mp h)
  have b : EqualGaps c (gaps m F.root s.2) := fun _ h => hb _ (d.bottom.mem_iff.mp h)
  let a := c (initial m F.root s.1)
  have rt := t.read v.1 (a := a) rfl
  have rb := b.read (v.2.nodup v.1) (a := a) (congrArg c d.meet.symm)
  intro i hi
  exact (tone_iff v hi a false _).mpr
    ((rt.pin i hi false).symm.trans (rb.pin i (v.2.mem_iff.mp hi) false))

end Qwe.Rauzy.Inversion
