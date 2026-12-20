import Qwe.PaperOrderCode
import Qwe.LocalLift
namespace Qwe.Rauzy.Near
open Marked Finite Select

variable {s t : State} {u w l : List Nat} {p : Local.Row} {i : Nat}

theorem ordered_project (v : Proper s)
    (perm : u.Perm w) (sub : u ⊆ names s.1)
    (head : u.head? = some (X s)) (head' : w.head? = some (Y s))
    (up : u.Pairwise (fun i j => U s i < U s j))
    (down : w.Pairwise (fun i j => V s i < V s j)) :
    ∃ t, Projects s t ∧ Bare (state (code s u w)) t := by
  have hx : X s ∈ u := by obtain ⟨_,e⟩ := List.head?_eq_some_iff.mp head; rw [e]; simp
  have hy : Y s ∈ u := perm.mem_iff.mpr (by
    obtain ⟨_,e⟩ := List.head?_eq_some_iff.mp head'; rw [e]; simp)
  have eq (i : Nat) : keep s u i = true ↔ i ∈ u := by
    simp only [keep,decide_eq_true_eq,kept,List.mem_cons]
    exact ⟨fun h => h.elim (fun e => e.symm ▸ hx) (fun a => a.elim (fun e => e.symm ▸ hy) id),
      fun h => .inr (.inr h)⟩
  have top : names (cut s u).1 = u :=
    (names_cut_top ..).trans (ordered_names v.1.1 sub eq up)
  have bot : names (cut s u).2 = w :=
    (names_cut_bot ..).trans (ordered_names (v.1.2.nodup v.1.1)
      (fun _ m => v.1.2.mem_iff.mp (sub (perm.mem_iff.mpr m)))
      (fun i => (eq i).trans perm.mem_iff) down)
  have h := represented (s := s) (cut_valid v u) top bot (fun i m => cut_neg v (by rwa [Mem,top]))
  obtain ⟨x,y⟩ := ready v u
  obtain ⟨t,d,m⟩ := Projection.project (keep s u) v.1 v.2.1 x y
  refine ⟨t,⟨_,d,x,y,m⟩,?_⟩
  rw [Bare,←m.blank_restrict]
  exact h

end Qwe.Rauzy.Near
