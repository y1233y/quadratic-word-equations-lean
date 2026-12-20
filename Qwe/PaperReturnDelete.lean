import Qwe.PaperReturnGroups
import Qwe.PaperCycleBound

/-! Remove all empty groups from a signed template. The nonempty
positions carry exactly the two orders of the contracted pair. -/
namespace Qwe.Rauzy.Return.Paper
open Select
variable {s t : State} {f : Nat → Nat} {d : Bool} {i j : Nat}

/-- Delete the unused names of t. The two initial names are occupied. -/
def restricted (s t : State) (f : Nat → Nat) := cut t ((names s.1).map f)

namespace Groups
variable (h : Groups s t d f)
include h

theorem kept_iff (v : Proper s) : Mem (restricted s t f) i ↔ ∃ x, Mem s x ∧ f x = i := by
  rw [restricted,mem_cut]
  constructor
  · rintro ⟨_,m⟩
    simp only [kept,List.mem_cons,List.mem_map] at m
    rcases m with rfl|rfl|m
    · exact ⟨_,head_mem v d,h.top⟩
    · exact ⟨_,head_mem v (!d),h.bottom⟩
    · exact m
  · rintro ⟨x,m,rfl⟩
    exact ⟨h.mem m,List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_map_of_mem m))⟩

theorem hit (v : Proper s) (m : Mem s i) : Mem (restricted s t f) (f i) :=
  (h.kept_iff v).mpr ⟨_,m,rfl⟩

theorem across (a : Mem s i) (b : Mem s j) (diff : f i ≠ f j) :
    Edge s i j ↔ Edge t (f i) (f j) := by
  obtain ⟨l,r⟩ := h.order a b diff
  have swap : (pos s d i < pos s d j ↔ pos s (!d) i < pos s (!d) j) ↔
      (U s i < U s j ↔ V s i < V s j) := by
    cases d
    · exact Iff.rfl
    · exact iff_comm
  rw [Edge,Edge,←swap,l,r]

theorem compact (v : Proper s) (w : Proper t) : Proper (restricted s t f) := by
  have vs := cut_valid w ((names s.1).map f)
  refine ⟨vs,cut_distinct w _,Connected.irred ?_ vs⟩
  intro P start closed z mz
  have mapped {i j : Nat} (a : Mem s i) (b : Mem s j) (e : Edge s i j) (p : P (f i)) :
      P (f j) := by
    by_cases eq : f i = f j
    · exact eq ▸ p
    have l := h.hit v a
    have r := h.hit v b
    apply closed l r _ p
    rw [restricted,Edge,cut_u l r,cut_v w l r]
    exact (h.across a b eq).mp e
  have first : P (f (head s d)) := by
    rw [h.top,←cut_x w ((names s.1).map f)]
    exact start
  have seed : P (f (X s)) := by
    cases d
    · exact first
    · apply mapped (y_mem v) (x_mem v) _ first
      have e := v_ne v (y_mem v) (x_mem v) (xy v).symm
      rw [Edge,u_zero v,v_zero v]
      rw [v_zero v] at e
      omega
  obtain ⟨x,m,rfl⟩ := (h.kept_iff v).mp mz
  exact connected v (fun u => P (f u)) seed mapped x m

theorem delete_empty (v : Proper s) (w : Proper t) :
    Marked.mu (restricted s t f) ≤ Marked.mu t := by
  obtain ⟨a,b⟩ := Select.ready w ((names s.1).map f)
  exact Seven.Deletion.mu_mono w (h.compact v w) a b rfl

end Groups
end Qwe.Rauzy.Return.Paper
