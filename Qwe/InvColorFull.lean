import Qwe.InvColorCycles
import Qwe.PaperDiagramCount

/-! One alternating cycle forces all jump bits of a kernel vector to
vanish. For the geometric argument, transfer the count of alternating
cycles between displays by their point isomorphism (§6.1). -/
namespace Qwe.Rauzy
open Diagram

namespace Inversion
open Marked

theorem full_of_one_cycle {s : State} (v : Proper s) (one : Marked.cycles s = 1) :
    Full (mat s) (names s.1) := by
  obtain ⟨r,_,m,d⟩ := frame_ok v.1 v.2.1
  obtain ⟨u,eq⟩ := List.length_eq_one_iff.mp one
  intro x k i hi
  obtain ⟨y,read⟩ := classes_read d r v k false
  have same (b : Bool) : Connected (frame s) (m i b) = u := by
    have mem := classes_mem _ (pin_points d r v i hi b)
    rw [eq] at mem
    exact List.mem_singleton.mp mem
  rw [←read.jump_eq i hi,jump,same false,same true]
  simp

theorem full_iff_one_cycle {s : State} (v : Proper s) :
    Full (mat s) (names s.1) ↔ Marked.cycles s = 1 :=
  ⟨one_cycle v,full_of_one_cycle v⟩

end Inversion

theorem Marked.connected_of_one_cycle {s : State} (v : Proper s) (one : Marked.cycles s = 1)
    {F : Frame} {m : Place} (d : Displays F m s) (r : Regular F)
    (x y : Point) (mx : x ∈ F.points) (my : y ∈ F.points) : Marked.Connected F x y := by
  rw [Seven.count_classes v d r] at one
  obtain ⟨u,eq⟩ := List.length_eq_one_iff.mp one
  have same (z) (h : z ∈ F.points) : Marked.Connected F z = u :=
    List.mem_singleton.mp (eq ▸ Marked.classes_mem z h)
  exact (Marked.same_class x y).mp ((same _ mx).trans (same _ my).symm)

end Qwe.Rauzy
