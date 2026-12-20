import Qwe.BackNet
import Qwe.Drawing

/-! §4.4. An arbitrary solution of the two readings gives vertex
    walks for every equation of the preprocessed system. -/
namespace Qwe.Dual

theorem layout_back (r : Rows) (cs : List CTag) (xs : List Nat)
    (bs : Selections) (p : Paired)
    (ne : ∀ e ∈ r, e.1 ≠ [] ∧ e.2 ≠ [])
    (nc : cs.Nodup) (nx : xs.Nodup)
    (mk : (marks r).Perm (cs.map Sum.inl ++
      xs.flatMap (fun x => [Sum.inr (x,false), Sum.inr (x,true)])))
    (layout : Layout r cs xs bs p) (z : Signed.Assignment)
    (sol : Signed.Solves z (equations p)) :
    ∃ n : Net r xs, n.V.length = Signed.H z (equations p) + p.length := by
  obtain ⟨b⟩ := draw_board r cs xs bs p nc layout z sol
  exact board_back r cs xs bs p ne nc nx mk layout z b

namespace Layout

variable {r : Rows} {cs : List CTag} {xs : List Nat} {bs : Selections}
    {p : Paired} {z : Signed.Assignment}

theorem routes (layout : Layout r cs xs bs p)
    (ne : ∀ e ∈ r, e.1 ≠ [] ∧ e.2 ≠ [])
    (nc : cs.Nodup) (nx : xs.Nodup)
    (mk : (marks r).Perm (cs.map Sum.inl ++
      xs.flatMap (fun x => [Sum.inr (x,false), Sum.inr (x,true)])))
    (sol : Signed.Solves z (equations p)) :
    ∃ (f : Recover.Links) (l : Nat → Nat) (g : Val) (starts : List Nat),
      f.points.length = Signed.H z (equations p) + p.length ∧
      Recover.Routed f l g (forget r) starts := by
  obtain ⟨n,len⟩ := layout_back r cs xs bs p ne nc nx mk layout z sol
  have vars : ∀ x b, Sum.inr (x,b) ∈ marks r → x ∈ xs := by
    intro x b m
    have h := mk.mem_iff.mp m
    cases b <;> simpa using h
  exact ⟨_,_,_,_,len,n.routes ne vars⟩

theorem recover (layout : Layout r cs xs bs p)
    (ne : ∀ e ∈ r, e.1 ≠ [] ∧ e.2 ≠ [])
    (nc : cs.Nodup) (nx : xs.Nodup)
    (mk : (marks r).Perm (cs.map Sum.inl ++
      xs.flatMap (fun x => [Sum.inr (x,false), Sum.inr (x,true)])))
    (sol : Signed.Solves z (equations p)) :
    ∃ h, sysSolves h (forget r) ∧
      common h (forget r) ≤ Signed.H z (equations p) + p.length := by
  obtain ⟨b⟩ := draw_board r cs xs bs p nc layout z sol
  exact board_solution ne nc nx mk layout b

end Layout
end Qwe.Dual
