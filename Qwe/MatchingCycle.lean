import Qwe.MatchingPerfect

/-!
# Alternating cycles of a displayed row

The gaps and the auxiliary matching of one row alternate from its
initial finish back to that point. Every point is visited exactly once.
-/
namespace Qwe.Rauzy.Diagram

inductive Alternates (E D : List Pair) : Point → List Point → Point → Prop where
  | done {a : Point} : Alternates E D a [] a
  | step {a b c z : Point} {l : List Point} :
      (a,b) ∈ E → (b,c) ∈ D → Alternates E D c l z → Alternates E D a (a::b::l) z

variable {F : Frame} {m : Place} {s : State} {z : Point} {u : Row} {E D : List Pair}

private theorem walk (u : Row) (a b : Point)
    (first : (a,initial m z u) ∈ E)
    (edges : endpoints (gaps m z u) ⊆ E)
    (vars : pairs m u ⊆ D) (close : (z,b) ∈ D) :
    Alternates E D a (a :: (ends m u ++ [z])) b := by
  induction u generalizing a with
  | nil => exact .step first close .done
  | cons c u ih =>
    have var : (entry m c, exit m c) ∈ D := by
      apply vars
      change _ ∈ mates (m c.name false) (m c.name true) ++ pairs m u
      apply List.mem_append_left
      cases h : c.sign <;> simp [mates,entry,exit,h]
    have gap : (exit m c, initial m z u) ∈ E := edges List.mem_cons_self
    have rest : endpoints (gaps m z u) ⊆ E :=
      fun _ h => edges (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h))
    have tail : pairs m u ⊆ D :=
      fun _ h => vars (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h))
    exact .step first var (ih _ gap rest tail)

theorem Displays.cycle (h : Displays F m s) (r : Regular F) (b : Bool) (ne : side s b ≠ []) :
    ∃ l, l.Nodup ∧ l.Perm F.points ∧
      Alternates (endpoints (F.row b)) (auxiliary m F.root (side s b))
        (front m F.root (side s b)) l (front m F.root (side s b)) := by
  have perm := h.row b
  cases e : side s b with
  | nil => contradiction
  | cons c u =>
    rw [e] at perm
    let l := exit m c :: (ends m u ++ [F.root])
    have eq : (gaps m F.root (c::u)).map Prod.fst = l :=
      (List.cons.inj (sources m F.root (c::u))).2.symm
    have p : l.Perm F.points := by
      rw [← eq]
      exact (perm.map Prod.fst).trans (r.row_support b)
    have q : (endpoints (gaps m F.root (c::u))).Perm (endpoints (F.row b)) := perm.map _
    refine ⟨l,p.symm.nodup r.top,p,walk u (exit m c) (exit m c) ?_ ?_ ?_ ?_⟩
    · exact q.mem_iff.mp List.mem_cons_self
    · exact fun _ m => q.mem_iff.mp (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ m))
    · exact fun _ m => List.mem_append_right _ m
    · exact List.mem_cons_self

end Qwe.Rauzy.Diagram
