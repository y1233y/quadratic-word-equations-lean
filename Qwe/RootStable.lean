import Qwe.RootEquiv
import Qwe.MarkerTrace
import Qwe.ChainsFrame
import Qwe.Parity

/-! Marker identities can be permuted and read in either direction.
Ordinary gaps in contracted rows remain outside the marker set. -/
namespace Qwe.Rauzy.Markers

open Diagram Chains.Distribution

variable {F : Frame} {m : Place} {z s t : State} {a : Act} {A B : Lists}

theorem Plan.ids_supported {E : Graph} {ns : List Nat} {k : Nat}
    (p : Plan E k A B) (sup : Supported E ns) (nd : ns.Nodup) :
    (ids ns A).Perm (ids ns B) := by
  induction p with
  | idle => exact .rfl
  | step h _ ih =>
    cases h with
    | @one A x i j e f a b z edge _ slot =>
      obtain ⟨hi,hj,_⟩ := sup edge
      exact ((pop_ids nd hi (at_end e (x,a) (A i))).trans (pop_ids nd hj slot).symm).trans ih

theorem Batch.ids_perm (batch : Batch s a A B) (v : Valid s) (ds : Distinct s)
    (h : Move s a t) : (ids (names s.1) A).Perm (ids (names t.1) B) := by
  obtain ⟨_,p⟩ := batch
  have id := p.ids_supported (fun g => g.inside v ds) v.1
  exact id.trans ((h.1.order.1.flatMap_right B).map Prod.fst)

theorem Trace.ids_perm (p : Trace s A t B) (v : Valid s) (ds : Distinct s) :
    (ids (names s.1) A).Perm (ids (names t.1) B) := by
  induction p with
  | nil => exact .rfl
  | cons h batch _ ih => exact (batch.ids_perm v ds h).trans (ih (h.valid v) h.distinct)

theorem unmarked {k : Nat} (d : Displays F m z) (r : Regular F) (c : Cost k s t)
    (no : ∀ b, ∀ x ∈ head s b, ¬marker F b x.gap) :
    ∀ b, ∀ x ∈ head t b, ¬marker F b x.gap := by
  classical
  let tag (b : Bool) (g : Signed.Row) := if marker F b g then 1 else 0
  have bar (b : Bool) : Parity.Stable (tag b) := by
    intro g
    simp only [tag,marker_bar d r]
  have q := c.tags_perm (bar false) (bar true)
  intro b x hx yes
  have perm : (Parity.tags (tag b) (head s b)).Perm (Parity.tags (tag b) (head t b)) := by
    cases b
    · exact q.top
    · exact q.bottom
  have mem : 1 ∈ Parity.tags (tag b) (head t b) :=
    List.mem_map.mpr ⟨x,hx,by simp [tag,yes]⟩
  obtain ⟨y,hy,eq⟩ := List.mem_map.mp (perm.mem_iff.mpr mem)
  simp [tag,no b y hy] at eq

theorem stable (M : Kit) (d : Displays F m z) (r : Regular F) (v : Proper s)
    (h : Move s a t) (batch : Batch s a A B)
    (yes : ∀ i ∈ ids (names s.1) A, ∀ b e, marker F b (directed (M.word b) (i,e)))
    (no : ∀ b, ∀ x ∈ head s b, ¬marker F b x.gap) :
    (∀ i ∈ ids (names t.1) B, ∀ b e, marker F b (directed (M.word b) (i,e))) ∧
      (∀ b, ∀ x ∈ head t b, ¬marker F b x.gap) :=
  ⟨fun i hi => yes i ((batch.ids_perm v.1 v.2.1 h).mem_iff.mpr hi),
    unmarked d r (Assembly.single h) no⟩

end Qwe.Rauzy.Markers
