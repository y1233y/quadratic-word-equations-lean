import Qwe.EndpointStep
import Qwe.EndpointLengths
import Qwe.EndpointSystem

/-! Lemma 10. The backward implication produces a route equipped with
the weights needed in Lemma 9. The two rows of the target are fixed. -/
namespace Qwe.Endpoint
open Runs

inductive Guided (labels : List Sym) : Pair → Pair → Pads → Prop where
  | done {s p} : Guided labels s s p
  | step {s f t p q m} : Turn s f → Bound.Single m (erase s) (erase f) →
      Subtract labels (wt p) m (wt q) → Guided labels f t q → Guided labels s t p

variable {s f t : Pair} {p : Pads} {w : List Nat} {labels : List Sym}

theorem Guided.route (g : Guided labels s t p) : Route s t := by
  induction g with
  | done => exact .nil _
  | step tr _ _ _ ih => exact .cons tr ih

private theorem follow {n : Nat} (nd : (keys s).Nodup) (perm : (flat s).Perm (flat t))
    (cov : Covers labels s) (h : Holds s t p w) (bound : w.length < n) :
    Guided labels s t p := by
  induction n generalizing s p w with
  | zero => omega
  | succ n ih =>
    rcases comparison nd perm h with rfl | ⟨x,y,u,v,rfl,choice,hx,hy⟩
    · exact .done
    have advance : Next labels (x::u,y::v) t p w :=
      choice.elim (fun a => left_next h a hx cov) (fun b => right_next h b hy cov)
    obtain ⟨f,q,z,m,tr,good,short,step,sub⟩ := advance
    exact .step tr step sub (ih ((tr.perm.map Prod.snd).nodup nd) (tr.perm.symm.trans perm)
      (fun _ e => cov ((tr.perm.map Prod.fst).mem_iff.mpr e)) good (by omega))

theorem guide (nd : (keys s).Nodup) (perm : (flat s).Perm (flat t))
    (cov : Covers labels s) (h : Holds s t p w) : Guided labels s t p :=
  follow nd perm cov h (Nat.lt_succ_self _)

theorem lemma10 (nd : (keys s).Nodup) (perm : (flat s).Perm (flat t)) :
    Route s t ↔ ∃ h, sysSolves h (system s t) := by
  rw [system_iff]
  refine ⟨Route.realize,?_⟩
  rintro ⟨p,w,h⟩
  exact (guide nd perm (List.Subset.refl _) h).route

end Qwe.Endpoint
