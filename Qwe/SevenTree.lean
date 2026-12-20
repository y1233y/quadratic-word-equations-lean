import Qwe.SevenOpen
import Qwe.PaperCycleBound

/-! §9.2. Adjoin the missing pairs to the alternating cycles.
The seven-name projection is connected. At μ = 6 the number of added
edges is one less than the number of cycles, so each edge is a bridge. -/
namespace Qwe.Rauzy.Seven
open Diagram Marked
variable {s t : State} {F : Frame} {m : Place} {x y : Point} {e : Nat}

theorem hidden_connected (v : Proper s) (d : Displays F m s) (p : Projects s t) (q : Q t)
    (hx : x ∈ F.points) (hy : y ∈ F.points) : Joined F m (Hidden s t) x y := by
  obtain ⟨_,_,ht,hb,model⟩ := p
  obtain ⟨r,_,n,a⟩ := frame_ok q.1.1 q.1.2.1
  obtain ⟨f,h⟩ := Deletion.lift v q.1 ht hb model.blank_restrict d a r
  obtain ⟨u,hu,z⟩ := h.cover _ hx
  obtain ⟨w,hw,last⟩ := h.cover _ hy
  have conn := connected_of_one_cycle q.1 q.2.2.1 a r u w hu hw
  exact z.trans ((h.send conn).trans last.symm)

theorem hidden_bridge (v : Proper s) (d : Displays F m s) (r : Regular F)
    (p : Projects s t) (q : Q t) (six : mu s = 6) (h : Hidden s t e) :
    ¬ Joined F m (fun i => Hidden s t i ∧ i ≠ e) (m e false) (m e true) := by
  have pp := p
  obtain ⟨_,_,_,_,model⟩ := p
  obtain ⟨js,_,mem,len⟩ := Deletion.list_hidden v model.blank_restrict
  have size := q.2.1
  rw [mu_eq v.1 v.2.1,count_classes v d r] at six
  have root : F.root ∈ F.points :=
    ((auxiliary_support m F.root (show s.1 ≠ [] from Trace.nonempty v.2.1 false)).trans
      (d.top.map Prod.fst)).mem_iff.mp List.mem_cons_self
  exact Deletion.bridge (js:=js)
    (fun i hi => Inversion.pin_points d r v i ((mem i).mp hi).1) mem (by omega)
    (fun _ hx => hidden_connected v d pp q hx root) h

theorem separating_pair (v : Proper s) (d : Displays F m s) (r : Regular F)
    (p : Projects s t) (q : Q t) (six : mu s = 6)
    (hx : x ∈ F.points) (hy : y ∈ F.points) (apart : ¬Connected F x y) :
    ∃ e, Hidden s t e ∧ ¬ Joined F m (fun i => Hidden s t i ∧ i ≠ e) x y := by
  have pp := p
  obtain ⟨_,_,_,_,model⟩ := p
  obtain ⟨js,nd,mem,_⟩ := Deletion.list_hidden v model.blank_restrict
  exact Deletion.separate (fun _ hi => hidden_bridge v d r pp q six hi) apart js nd
    (fun i => (mem i).mp)
    ((hidden_connected v d pp q hx hy).map (fun i hi => .pair ((mem i).mpr hi)))

end Qwe.Rauzy.Seven
