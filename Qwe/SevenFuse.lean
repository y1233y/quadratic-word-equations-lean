import Qwe.SevenSlots

/-! A reversible encoding of surviving gap words. Two fresh labels,
one per row, are reserved for the new edges created by a deletion.
This also handles empty words and words equal to their own reverse. -/
namespace Qwe.Rauzy.Seven.Fuse
open Diagram Parity

private def up : Sym → Sym
  | .var i => .var i
  | .con i => .con (i+2)
private def down : Sym → Sym
  | .var i => .var i
  | .con i => .con (i-2)

def code (g : Signed.Row) := g.map fun x => (up x.1,x.2)
private def decode (g : Signed.Row) := g.map fun x => (down x.1,x.2)
def slot (side b : Bool) : Signed.Row := [(.con side.toNat,b)]

private theorem inverse (g : Signed.Row) : decode (code g) = g := by
  induction g with
  | nil => rfl
  | cons x g ih =>
    rcases x with ⟨_|_,b⟩ <;> simp [decode,code,up,down] at ih ⊢ <;> exact ih

theorem code_bar (g : Signed.Row) : code (Signed.bar g) = Signed.bar (code g) := by
  simp [code,Signed.bar,List.map_reverse,Function.comp_def]

private theorem decode_bar (g : Signed.Row) :
    decode (Signed.bar g) = Signed.bar (decode g) := by
  simp [decode,Signed.bar,List.map_reverse,Function.comp_def]

def fresh (g : Signed.Row) : Prop := ∃ side b, g = slot side b

private theorem fresh_bar (g : Signed.Row) : fresh (Signed.bar g) ↔ fresh g := by
  have step {w : Signed.Row} (h : fresh w) : fresh (Signed.bar w) := by
    obtain ⟨s,b,rfl⟩ := h
    exact ⟨s,!b,rfl⟩
  exact ⟨fun h => by simpa using step h,step⟩

private theorem old (g : Signed.Row) : ¬fresh (code g) := by
  rintro ⟨s,b,h⟩
  cases g with
  | nil => contradiction
  | cons x l =>
    rcases x with ⟨_|_,c⟩ <;> cases s <;> simp [code,up,slot] at h

noncomputable def tag (t : Tag) (g : Signed.Row) : Nat := by
  classical
  exact if fresh g then 0 else t (decode g) + 1

theorem tag_code (t : Tag) (g : Signed.Row) : tag t (code g) = t g + 1 := by
  classical
  simp [tag,old,inverse]

theorem tag_slot (t : Tag) (s b : Bool) : tag t (slot s b) = 0 := by
  classical
  have : fresh (slot s b) := ⟨s,b,rfl⟩
  simp [tag,this]

theorem stable {t : Tag} (h : Parity.Stable t) : Parity.Stable (tag t) := by
  classical
  intro g
  simp only [tag,fresh_bar,decode_bar,h _]

noncomputable def table (a b : Contents) : Expansion := by
  classical
  let f := Expansion.labels (fun i => if i = 0 then a else b)
  refine ⟨fun g => if fresh g then f.fill g else ⟨decode g,[]⟩,?_⟩
  intro g
  simp only [fresh_bar,decode_bar,f.reverse]
  split <;> rfl

theorem table_slot (u v : Contents) (s b : Bool) :
    (table u v).fill (slot s b) =
      let c := if s then v else u
      if b then c.rev else c := by
  classical
  have : fresh (slot s b) := ⟨s,b,rfl⟩
  simp only [table,ite_eq_left this]
  cases s <;> cases b <;> rfl

theorem table_code (u v : Contents) (g : Signed.Row) :
    (table u v).fill (code g) = ⟨g,[]⟩ := by
  classical
  simp [table,old,inverse]

def mark (x : Cell) : Cell := {x with gap := code x.gap}
def arc (e : Arc) : Arc := (e.1,e.2.1,code e.2.2)

theorem expand_mark (a b : Contents) (l : Row) : expandRow (table a b) (l.map mark) = l := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    rw [List.map_cons,expandRow_cons,ih]
    simp [enlarge,mark,table_code]

theorem initial_mark (m : Place) (z : Point) (l : Row) :
    initial m z (l.map mark) = initial m z l := by cases l <;> rfl

theorem gaps_mark (m : Place) (z : Point) (l : Row) :
    gaps m z (l.map mark) = (gaps m z l).map arc := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    rw [List.map_cons,gaps,gaps,initial_mark,ih,List.map_append]
    simp only [both,List.map_cons,List.map_nil,arc,code_bar]
    rfl

theorem blank_mark (l : Row) : (l.map mark).map blankCell = l.map blankCell := by
  rw [List.map_map]; rfl

theorem tags_mark (t : Tag) (l : Row) : tags (tag t) (l.map mark) = (tags t l).map Nat.succ := by
  simp [tags,List.map_map,Function.comp_def,mark,tag_code]

end Qwe.Rauzy.Seven.Fuse
