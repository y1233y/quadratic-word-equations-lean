import Qwe.InvColorCycles
import Qwe.InvCapacity

/-! §10.3. A choice of the starting bit and all variable bits is
recoverable from the colors on alternating cycles and the bits on
the pivot set. The finite counting lemma gives the dimension bound. -/
namespace Qwe.Rauzy.Inversion
open Diagram Marked

private abbrev Slot := Sum (Point → Prop) Nat

private def readColor (F : Frame) (y : Slot → Bool) : Color :=
  fun z => y (.inl (Connected F z))

private def decode (s : State) (F : Frame) (m : Place) (p : List Nat)
    (y : Slot → Bool) : Option Nat → Bool
  | none => readColor F y (initial m F.root s.1)
  | some i => if i ∈ p then y (.inr i) else jump m (readColor F y) i

variable {s : State} {p : List Nat} {F : Frame} {m : Place}

private theorem needed (v : Proper s) (d : Displays F m s) (r : Regular F)
    (y w : Slot → Bool)
    (same : ∀ i ∈ (classes F).map Sum.inl ++ p.map Sum.inr, y i = w i) :
    ∀ j ∈ none :: (names s.1).map some, decode s F m p y j = decode s F m p w j := by
  have eq (z : Point) (hz : z ∈ F.points) : readColor F y z = readColor F w z :=
    same _ (List.mem_append_left _ (List.mem_map_of_mem (classes_mem z hz)))
  intro j hj
  rcases List.mem_cons.mp hj with rfl|mem
  · have h : Trace.Good F m s := ⟨r,d,v.1,v.2.1⟩
    exact eq _ h.origin_mem
  · obtain ⟨i,hi,rfl⟩ := List.mem_map.mp mem
    rw [decode,decode]
    by_cases inP : i ∈ p
    · rw [ite_eq_left inP,ite_eq_left inP]
      exact same _ (List.mem_append_right _ (List.mem_map_of_mem inP))
    · rw [ite_eq_right inP,ite_eq_right inP,jump,jump,
        eq _ (pin_points d r v i hi false),eq _ (pin_points d r v i hi true)]

private theorem realize (v : Proper s) (d : Displays F m s) (r : Regular F)
    (sp : Spans (mat s) (names s.1) p) (x : Option Nat → Bool) :
    ∃ y : Slot → Bool, ∀ j ∈ none :: (names s.1).map some, decode s F m p y j = x j := by
  obtain ⟨z,k,agree⟩ := sp (fun i => x (some i))
  obtain ⟨c,h⟩ := classes_read d r v k (x none)
  let y : Slot → Bool := Sum.elim c (fun i => x (some i))
  refine ⟨y,?_⟩
  intro j hj
  rcases List.mem_cons.mp hj with rfl|mem
  · exact h.start
  · obtain ⟨i,hi,rfl⟩ := List.mem_map.mp mem
    rw [decode]
    by_cases inP : i ∈ p
    · rw [ite_eq_left inP]; rfl
    · rw [ite_eq_right inP]
      exact (h.jump_eq _ hi).trans (agree i hi inP)

theorem span_bound (v : Proper s) (sp : Spans (mat s) (names s.1) p) :
    s.1.length + 1 ≤ Marked.cycles s + p.length := by
  obtain ⟨r,_,m,d⟩ := frame_ok v.1 v.2.1
  have nd : (none :: (names s.1).map some).Nodup :=
    List.nodup_cons.mpr ⟨by simp,List.Pairwise.map _
      (fun _ _ ne eq => ne (Option.some.inj eq)) v.1.1⟩
  have h := capacity nd (decode s (frame s) m p) (needed v d r) (realize v d r sp)
  simpa [cycles,names] using h

end Qwe.Rauzy.Inversion
