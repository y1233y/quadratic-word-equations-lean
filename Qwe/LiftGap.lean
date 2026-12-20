import Qwe.RauzyCore
import Qwe.Pack

/-! Directed gaps containing deleted occurrences, §6.2. An expanded gap
begins with a gap of the full row and may contain zero or more deleted
occurrences, each with its own following gap. -/

namespace Qwe.Rauzy

structure Contents where
  first : Signed.Row
  hidden : Row
  deriving DecidableEq, Repr

namespace Contents

def invert (g : Signed.Row) : Row → Contents
  | [] => ⟨Signed.bar g,[]⟩
  | c::t =>
    let r := invert c.gap t
    ⟨r.first,r.hidden ++ [⟨c.name,!c.sign,Signed.bar g⟩]⟩

def rev (z : Contents) := invert z.first z.hidden

def word (z : Contents) := z.first ++ pack z.hidden

private theorem invert_last (g : Signed.Row) (t : Row) (c : Cell) :
    invert g (t ++ [c]) =
      ⟨Signed.bar c.gap, ⟨c.name,!c.sign,(invert g t).first⟩ :: (invert g t).hidden⟩ := by
  induction t generalizing g with
  | nil => rfl
  | cons x t ih =>
    simp only [List.cons_append,invert,ih]

@[simp] theorem rev_rev (z : Contents) : z.rev.rev = z := by
  rcases z with ⟨g,t⟩
  induction t generalizing g with
  | nil => simp [rev,invert]
  | cons c t ih =>
    have aux := ih c.gap
    unfold rev at aux ⊢
    dsimp only at aux ⊢
    rw [invert,invert_last]
    rw [aux]
    simp

@[simp] theorem word_rev (z : Contents) : z.rev.word = Signed.bar z.word := by
  rcases z with ⟨g,t⟩
  induction t generalizing g with
  | nil => simp [word,rev,invert]
  | cons c t ih =>
    have aux := ih c.gap
    simp only [word,rev,invert,pack_append,pack_cons,pack_nil] at aux ⊢
    rw [← List.append_assoc,aux]
    simp [Signed.bar]

@[simp] theorem names_rev (z : Contents) : names z.rev.hidden = (names z.hidden).reverse := by
  rcases z with ⟨g,t⟩
  induction t generalizing g with
  | nil => rfl
  | cons c t ih =>
    have aux := ih c.gap
    simp only [names,rev,invert,List.map_append,List.map_cons,List.map_nil,List.reverse_cons] at aux ⊢
    rw [aux]

end Contents

/-- A table gives each gap its contents in both directions. -/
structure Expansion where
  fill : Signed.Row → Contents
  reverse : ∀ g, fill (Signed.bar g) = (fill g).rev

def enlarge (d : Expansion) (x : Cell) : Row :=
  ⟨x.name,x.sign,(d.fill x.gap).first⟩ :: (d.fill x.gap).hidden

def expandRow (d : Expansion) (u : Row) := u.flatMap (enlarge d)

def expandState (d : Expansion) (s : State) : State := (expandRow d s.1,expandRow d s.2)

@[simp] theorem expandRow_cons (d : Expansion) (x : Cell) (u : Row) :
    expandRow d (x::u) = enlarge d x ++ expandRow d u := rfl

@[simp] theorem expandRow_append (d : Expansion) (u v : Row) :
    expandRow d (u ++ v) = expandRow d u ++ expandRow d v :=
  List.flatMap_append

theorem names_expandRow (d : Expansion) (u : Row) :
    names u ⊆ names (expandRow d u) := by
  intro i h
  obtain ⟨x,m,rfl⟩ := List.mem_map.mp h
  exact List.mem_map.mpr ⟨_,List.mem_flatMap.mpr ⟨x,m,List.mem_cons_self ..⟩,rfl⟩


/-- Arbitrary individually labeled gaps, with a neutral default for
words that are not single labels. -/
def Expansion.labels (f : Nat → Contents) : Expansion where
  fill
    | _ :: _ :: _ => ⟨[],[]⟩
    | [(.con i,false)] => f i
    | [(.con i,true)] => (f i).rev
    | _ => ⟨[],[]⟩
  reverse := by
    intro g
    cases g with
    | nil => rfl
    | cons p g =>
      cases g with
      | nil =>
        rcases p with ⟨_ | _,d⟩ <;> cases d <;> simp [Signed.bar] <;> rfl
      | cons x g =>
        have len : 2 ≤ (Signed.bar (p::x::g)).length := by simp
        generalize Signed.bar (p::x::g) = v at len ⊢
        cases v with
        | nil => cases len
        | cons z v => cases v with
          | nil => simp at len
          | cons => rfl

def OnGaps (P : Signed.Row → Prop) (u : Row) : Prop := ∀ x ∈ u, P x.gap

private theorem on_cons (P : Signed.Row → Prop) (x : Cell) (u : Row) :
    OnGaps P (x::u) ↔ P x.gap ∧ OnGaps P u := by simp [OnGaps]

private theorem on_append (P : Signed.Row → Prop) (u v : Row) :
    OnGaps P (u ++ v) ↔ OnGaps P u ∧ OnGaps P v := by simp [OnGaps]; grind

theorem Win.gaps {u v t : Row} (h : Win u v t) (P : Signed.Row → Prop)
    (bar : ∀ g, P (Signed.bar g) ↔ P g) : OnGaps P v ↔ OnGaps P t := by
  cases h <;> simp only [on_cons,on_append,bar] <;> grind

theorem Path.gaps {s t : State} {as : List Act} (h : Path s as t)
    (P : Signed.Row → Prop) (bar : ∀ g, P (Signed.bar g) ↔ P g) :
    (OnGaps P s.1 ∧ OnGaps P s.2) ↔ (OnGaps P t.1 ∧ OnGaps P t.2) := by
  induction h with
  | nil => exact Iff.rfl
  | @cons s u t a as m _ ih =>
    apply Iff.trans _ ih
    rcases a with ⟨b,e⟩
    have turn : Turn s b u := m.1
    cases turn with
    | top w _ => exact and_congr Iff.rfl (w.gaps P bar)
    | bottom w _ => exact and_congr (w.gaps P bar) Iff.rfl

/-- Directed gap contents at either endpoint determine their values at
the other endpoint. This concerns the entries actually used. -/
theorem Path.gap_agreement {s t : State} {as : List Act} (h : Path s as t)
    (d e : Expansion) :
    let P := fun g => d.fill g = e.fill g
    (OnGaps P s.1 ∧ OnGaps P s.2) ↔ (OnGaps P t.1 ∧ OnGaps P t.2) := by
  apply h.gaps
  intro g
  rw [d.reverse,e.reverse]
  exact ⟨fun k => by simpa using congrArg Contents.rev k,congrArg Contents.rev⟩

end Qwe.Rauzy
