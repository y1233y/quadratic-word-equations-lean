import Qwe.ShuffleChange

/-! A single extraction and insertion in the two head directions
is realized by three runs or fewer. -/
namespace Qwe.Rauzy.Shuffle
open Chains
open Markers (Lists Token Word setL put Slot Shift Dart)

variable (top bottom : Nat → Signed.Row) {A B : Lists}

def orient (b : Bool) (w : Markers.Word) := if b then Signed.bar w else w

def SlotAtHeads (x y : Cell) (A B : Lists) : Prop :=
  ∃ a u v,
    orient x.sign (A x.name) = a :: orient x.sign (B x.name) ∧
    orient y.sign (A y.name) = u ++ v ∧
    orient y.sign (B y.name) = u ++ a :: v

theorem at_heads {x y : Cell} {i : Nat} {e f : Bool} {z : Markers.Word}
    (ne : x.name ≠ y.name) (sign : (e ^^ x.sign) = (f ^^ y.sign))
    (slot : Slot (A y.name) (i,f) z) :
    SlotAtHeads x y (setL A x.name (Markers.put x.sign (i,e) (A x.name))) (setL A y.name z) := by
  obtain ⟨u,v,eq,rfl⟩ := slot
  refine ⟨(i,f ^^ y.sign),if y.sign then Signed.bar v else u,
    if y.sign then Signed.bar u else v,?_,?_,?_⟩
  · rw [←sign]
    cases hx : x.sign <;> simp [orient,Markers.put,ne]
    simp [Signed.bar]
  · cases hy : y.sign <;> simp [orient,ne.symm,eq]
  · cases hy : y.sign <;> simp [orient,Signed.bar]

abbrev cards (A : Lists) := Distribution.deck A top bottom
abbrev seq (A : Lists) (x : Cell) := (Board.strand (cards top bottom A) x).ps
def gaps (b : Bool) (w : Markers.Word) :=
  w.map (Distribution.directed (if b then bottom else top))

theorem readings (A : Lists) (x : Cell) (b : Bool) :
    Strand.gaps b (seq top bottom A x) = gaps top bottom b (orient x.sign (A x.name)) := by
  have h := Distribution.words top bottom A b x
  rw [Board.initial _ x false [] b] at h
  rw [own,Deck.readings,List.map_append,List.map_cons,List.map_nil] at h
  apply List.append_cancel_right (bs := [x.gap])
  simpa [Deck.readings,atoms,project,List.map_map,Function.comp_def,Board.handle,seq,
    Strand.gaps,gaps,cards,orient] using h

theorem seq_length (A : Lists) (x : Cell) :
    (seq top bottom A x).length = (orient x.sign (A x.name)).length := by
  simpa [Strand.gaps,gaps] using congrArg List.length (readings top bottom A x true)

theorem insert_mix (x : Link) (u v : Links) :
    Mix [x] (u ++ v) (List.replicate u.length false ++ true::List.replicate v.length false)
      (u ++ x::v) := by
  induction u with
  | nil => exact .top (Board.all_bottom v)
  | cons _ _ ih =>
    rw [List.length_cons,List.replicate_succ]
    exact .bottom ih

namespace Board
variable (c : Board)

private theorem take_parts {x : Cell} {u v : Markers.Word}
    (h : orient x.sign (A x.name) = u ++ v) :
    ∃ p q, seq top bottom A x = p ++ q ∧ ∀ b,
      Strand.gaps b p = gaps top bottom b u ∧ Strand.gaps b q = gaps top bottom b v := by
  let z := seq top bottom A x
  refine ⟨z.take u.length,z.drop u.length,(List.take_append_drop _ _).symm,?_⟩
  intro b
  have eq := readings top bottom A x b
  rw [h,gaps,List.map_append] at eq
  have sz : (z.take u.length).length = u.length := by
    simp [z,seq_length,h]
  rw [show seq top bottom A x = z.take u.length ++ z.drop u.length from
    (List.take_append_drop _ _).symm,Strand.gaps,List.map_append] at eq
  exact List.append_inj eq (by simp only [Strand.gaps,gaps,List.length_map,sz])

theorem single (v : Valid c.input) (m : Turn c.input false c.output)
    (vd : (cards top bottom A).Disjoint c.input.1)
    (ve : (cards top bottom B).Disjoint c.input.1)
    (same : c.Unchanged (cards top bottom A) (cards top bottom B))
    (h : SlotAtHeads c.x c.y A B) :
    ∃ as t i j, Path ((cards top bottom A).expand c.input) as t ∧
      Equivalent t ((cards top bottom B).expand c.output) ∧
      as.map Prod.fst = List.replicate i false ++ true::List.replicate (j+1) false := by
  obtain ⟨a,u,w,src,dst,new⟩ := h
  obtain ⟨p,q,hq,parts⟩ := take_parts top bottom dst
  have len := seq_length top bottom A c.x
  rw [src,List.length_cons] at len
  obtain ⟨x,r,hx⟩ := List.exists_cons_of_ne_nil
    (show seq top bottom A c.x ≠ [] by intro h0; rw [h0,List.length_nil] at len; omega)
  have sx (b : Bool) :
      Strand.gaps b [x] = gaps top bottom b [a] ∧
      Strand.gaps b r = gaps top bottom b (orient c.x.sign (B c.x.name)) := by
    have eq := readings top bottom A c.x b
    rw [src,hx] at eq
    obtain ⟨e,g⟩ := List.cons.inj eq
    exact ⟨congrArg (fun i => [i]) e,g⟩
  have plan : Plan (seq top bottom A c.x) (seq top bottom A c.y)
      (List.replicate p.length false ++ true::List.replicate q.length false)
      false (p++x::q) r := by
    rw [hx,hq]
    exact .top (p := [x]) (insert_mix x p q)
  have win : Agree (cards top bottom B) c.x r := by
    intro b
    exact (sx b).2.trans (readings top bottom B c.x b).symm
  have lose : Agree (cards top bottom B) c.y (p++x::q) := by
    intro b
    apply Eq.trans _ (readings top bottom B c.y b).symm
    rw [new,show p++x::q = p++([x]++q) by rfl]
    have cat (t z : Links) : Strand.gaps b (t++z) = Strand.gaps b t ++ Strand.gaps b z :=
      List.map_append
    rw [cat,cat,(parts b).1,(parts b).2,(sx b).1]
    simp [gaps]
  obtain ⟨as,t,h',e,eq,_⟩ := c.step v m vd ve plan win lose same
  exact ⟨as,t,p.length,q.length,h',e,by rw [eq,List.replicate_succ']; simp⟩

end Board

theorem top_shift {s t : State} {a : Act} (v : Valid s) (m : Move s a t) (b : a.1 = false)
    (clean : (Markers.ids (names s.1) A).Nodup) (h : Shift (Dart s a) A B) :
    ∃ as u i j, Path ((cards top bottom A).expand s) as u ∧
      Equivalent u ((cards top bottom B).expand t) ∧
      as.map Prod.fst = List.replicate i false ++ true::List.replicate (j+1) false := by
  have turn : Turn s false t := b ▸ m.1
  obtain ⟨c,rfl,rfl⟩ := Board.of_turn turn v
  have vd := Distribution.Unique.disjoint (lists := A) (u := c.input.1) top bottom clean v.1
  cases h with
  | @one C k i j e f p q z edge sign slot =>
    obtain ⟨x,y,w,r,hx,hy,rfl,rfl,rfl,rfl⟩ := edge
    rw [Markers.head,b] at hx hy
    have ex : c.x = x := (List.cons.inj hx).1
    have ey : c.y = y := (List.cons.inj hy).1
    subst x y
    have H := at_heads c.diff sign slot
    have hi : c.x.name ∈ names c.input.1 := List.mem_cons_self
    have hj : c.y.name ∈ names c.input.1 := v.2.mem_iff.mpr List.mem_cons_self
    have src := Markers.pop_ids (B := C) v.1 hi (Markers.at_end c.x.sign (k,p) (C c.x.name))
    have dst := Markers.pop_ids (B := C) v.1 hj slot
    have perm := src.trans dst.symm
    have ve := Distribution.Unique.disjoint (lists := setL C c.y.name z)
      (u := c.input.1) top bottom (perm.nodup clean) v.1
    apply c.single top bottom v turn vd ve _ H
    intro i ni nj
    simp [cards,Distribution.deck,ni,nj]
end Qwe.Rauzy.Shuffle
