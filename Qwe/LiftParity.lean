import Qwe.CommonBlocks
import Qwe.Residual
import Qwe.LiftProject

/-! Parity under a common lift. If both projected states use the
same gap blocks up to direction, the difference modulo two can be
computed on either the projections or their expansions. -/
namespace Qwe.Rauzy.Parity

variable {s t : State} {d : Expansion} {a b l r : Tag} {F G : Nat → Contents}

/-- The name set and each row's label set are common. Each label
specifies one ordered block with its two possible orientations. -/
structure Common (d : Expansion) (a b : Tag) (s t : State) : Prop where
  names_perm : (names s.1).Perm (names t.1)
  labels : Transport a b s t
  top : ∃ F, Reads d a F s.1 ∧ Reads d a F t.1
  bottom : ∃ G, Reads d b G s.2 ∧ Reads d b G t.2

theorem common_lift (v : Valid s) (w : Valid t)
    (vs : Valid (expandState d s)) (vt : Valid (expandState d t))
    (small : Unique a b s) (big : Unique l r (expandState d s))
    (big' : Unique l r (expandState d t)) (hl : Stable l) (hr : Stable r)
    (c : Common d a b s t) :
    (I l r (expandState d s) + I l r (expandState d t)) % 2 =
      (I a b s + I a b t) % 2 := by
  obtain ⟨F,fs,ft⟩ := c.top
  obtain ⟨G,gs,gt⟩ := c.bottom
  have p := common_row hl fs ft c.names_perm c.labels.top v.1 small.1 vs.1 big.1 vt.1 big'.1
  have q := common_row hr gs gt (v.2.symm.trans (c.names_perm.trans w.2))
    c.labels.bottom (v.2.nodup v.1) small.2 (vs.2.nodup vs.1) big.2 (vt.2.nodup vt.1) big'.2
  rw [I_eq _ _ vs,I_eq _ _ vt,I_eq _ _ v,I_eq _ _ w]
  simp only [direct,expandState]
  omega

theorem equal_iff (v : Valid s) (w : Valid t)
    (vs : Valid (expandState d s)) (vt : Valid (expandState d t))
    (small : Unique a b s) (big : Unique l r (expandState d s))
    (big' : Unique l r (expandState d t)) (hl : Stable l) (hr : Stable r)
    (c : Common d a b s t) :
    I l r (expandState d s) = I l r (expandState d t) ↔ I a b s = I a b t := by
  have eq := common_lift v w vs vt small big big' hl hr c
  unfold I at eq ⊢
  omega

/-- Integer identifiers of the auxiliary constants used by Projection.project. -/
def slotTag : Tag
  | [(.con i,_)] => i
  | _ => 0

def Slots (r : Row) := ∀ x ∈ r, ∃ i b, x.gap = [(.con i,b)]

theorem slots_read (d : Expansion) {u : Row} (h : Slots u) :
    Reads d slotTag (fun i => d.fill [(.con i,false)]) u := by
  intro x m
  obtain ⟨i,b,e⟩ := h x m
  rw [e]
  cases b with
  | false => exact .inl rfl
  | true => exact .inr (d.reverse [(.con i,false)])

theorem slot_lift (v : Valid s) (w : Valid t)
    (vs : Valid (expandState d s)) (vt : Valid (expandState d t))
    (ns : (names s.1).Perm (names t.1)) (tr : Transport slotTag slotTag s t)
    (p : Slots s.1 ∧ Slots s.2) (q : Slots t.1 ∧ Slots t.2)
    (small : Unique slotTag slotTag s)
    (big : Unique tagIndex tagIndex (expandState d s))
    (big' : Unique tagIndex tagIndex (expandState d t)) :
    parity (expandState d s) = parity (expandState d t) ↔
      I slotTag slotTag s = I slotTag slotTag t :=
  equal_iff v w vs vt small big big' index_stable index_stable
    ⟨ns,tr,⟨_,slots_read d p.1,slots_read d q.1⟩,⟨_,slots_read d p.2,slots_read d q.2⟩⟩

end Qwe.Rauzy.Parity

namespace Qwe.Rauzy.Projection
open Parity

variable {d : Expansion} {s t u : State} {k : Nat → Bool}

theorem Model.slots (m : Model k u s d) : Slots s.1 ∧ Slots s.2 :=
  ⟨fun x h => ⟨_,_,m.topLabels x h⟩,fun x h => ⟨_,_,m.bottomLabels x h⟩⟩

theorem Model.unique_slots (m : Model k u s d) : Unique slotTag slotTag s := by
  have row (r : Row) (b : Bool) (nd : (names r).Nodup)
      (labs : ∀ x ∈ r, x.gap = [(.con (label b x.name),false)]) :
      (tags slotTag r).Nodup := by
    have e : tags slotTag r = (names r).map (label b) := by
      rw [tags,names,List.map_map]
      apply List.map_congr_left
      intro x h
      rw [labs x h]
      rfl
    rw [e]
    exact List.Pairwise.map _ (fun _ _ ne same => ne (labels_distinct same).2) nd
  exact ⟨row _ false m.valid.1 m.topLabels,
    row _ true (m.valid.2.nodup m.valid.1) m.bottomLabels⟩

/-- Compare a projection and a second state on the same retained
names and gap slots. No path between the two is required. -/
theorem Model.parity_iff (m : Model k u s d)
    (v : Valid u) (w : Valid t) (vt : Valid (expandState d t))
    (ns : (names s.1).Perm (names t.1)) (tr : Transport slotTag slotTag s t)
    (q : Slots t.1 ∧ Slots t.2) (big : Unique tagIndex tagIndex u)
    (big' : Unique tagIndex tagIndex (expandState d t)) :
    parity u = parity (expandState d t) ↔ I slotTag slotTag s = I slotTag slotTag t := by
  rw [←m.exactRows] at v big ⊢
  exact slot_lift m.valid w v vt ns tr m.slots q m.unique_slots big big'

end Qwe.Rauzy.Projection
