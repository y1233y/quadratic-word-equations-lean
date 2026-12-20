import Qwe.SevenHigh
import Qwe.InvColor
import Qwe.Pivot
import Qwe.RootCount

/-! Rank of a signed inversion matrix. A full principal subset may be
extended by symmetric pivots until it spans. The two coloring bounds
then identify its final size with μ + 1. -/
namespace Qwe.Rauzy

theorem Marked.cycles_le {s : State} (v : Proper s) : Marked.cycles s ≤ s.1.length := by
  obtain ⟨r,len,_,d⟩ := Marked.frame_ok v.1 v.2.1
  have le := Marked.Count.resources d r
  rw [len] at le
  unfold Marked.cycles
  omega

namespace Inversion

private theorem inside_cons {l p : List Nat} {i : Nat} (a : i ∈ l) (sub : p ⊆ l) :
    i::p ⊆ l := by
  intro j h
  rcases List.mem_cons.mp h with rfl|hi
  · exact a
  · exact sub hi

/-- If no diagonal entry remains, any nonzero entry of the symmetric
residual supplies two new pivots. A zero residual gives spanning. -/
theorem full_spanning {M : Matrix} {l p : List Nat} (nd : l.Nodup) (sym : Symm M l)
    (sub : p ⊆ l) (np : p.Nodup) (base : Full M p) :
    ∃ q, p ⊆ q ∧ q ⊆ l ∧ q.Nodup ∧ Full M q ∧ Spans M l q := by
  obtain ⟨C,elim⟩ := base.eliminate np
  by_cases diag : ∃ a ∈ l, residual M p C a a = true
  · obtain ⟨a,ha,hit⟩ := diag
    have fresh : a ∉ p := fun h => Bool.noConfusion (hit.symm.trans (elim.zero a h))
    have sub' := inside_cons ha sub
    have nd' := List.nodup_cons.mpr ⟨fresh,np⟩
    have dec := nd'.length_le_of_subset sub'
    obtain ⟨q,inc,rest⟩ := full_spanning nd sym sub' nd' (elim.one sym base sub ha hit)
    exact ⟨q,fun _ h => inc (List.mem_cons_of_mem _ h),rest⟩
  have off (i : Nat) (hi : i ∈ l) : residual M p C i i = false :=
    Bool.eq_false_iff.mpr (fun h => diag ⟨i,hi,h⟩)
  by_cases pair : ∃ a ∈ l, ∃ b ∈ l, residual M p C a b = true
  · obtain ⟨a,ha,b,hb,hit⟩ := pair
    have ne : a ≠ b := by
      rintro rfl
      exact Bool.noConfusion (hit.symm.trans (off a ha))
    have na : a ∉ p := fun h =>
      Bool.noConfusion (hit.symm.trans ((elim.symm sym sub a ha b hb).trans (elim.zero b h)))
    have nb : b ∉ p := fun h => Bool.noConfusion (hit.symm.trans (elim.zero a h))
    have sub' := inside_cons ha (inside_cons hb sub)
    have nd' : (a::b::p).Nodup := by simp [ne,na,nb,np]
    have dec := nd'.length_le_of_subset sub'
    have next := elim.pair sym base sub ha hb (by simp [off a ha,hit])
    obtain ⟨q,inc,rest⟩ := full_spanning nd sym sub' nd' next
    exact ⟨q,fun _ h => inc (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)),rest⟩
  refine ⟨p,List.Subset.refl _,sub,np,base,base.spans nd np sub ?_⟩
  intro x solved i hi
  rw [←residual_eq C sym sub (List.Subset.refl l) solved i]
  apply Chords.parity_zero
  intro j hj
  have eq : residual M p C i j = false :=
    Bool.eq_false_iff.mpr (fun h => pair ⟨i,hi,j,hj,h⟩)
  rw [eq,Bool.false_and]
termination_by l.length - p.length
decreasing_by all_goals simp only [List.length_cons] at dec ⊢; omega

variable {s : State} {q : List Nat}

theorem extend_full (v : Proper s) (sub : q ⊆ names s.1) (nd : q.Nodup)
    (full : Full (mat s) q) :
    ∃ p, q ⊆ p ∧ p ⊆ names s.1 ∧ p.Nodup ∧ Full (mat s) p ∧
      p.length = Marked.mu s + 1 := by
  obtain ⟨p,inc,sm,np,fp,sp⟩ := full_spanning v.1.1 (symmetric v) sub nd full
  have hi := full_mu v fp np sm
  have lo := span_bound v sp
  have := Marked.cycles_le v
  rw [Marked.mu_eq v.1 v.2.1] at hi ⊢
  exact ⟨p,inc,sm,np,fp,by omega⟩

theorem max_full (v : Proper s) :
    ∃ p, p ⊆ names s.1 ∧ p.Nodup ∧ Full (mat s) p ∧ p.length = Marked.mu s + 1 := by
  obtain ⟨p,_,ok⟩ := extend_full v (q := []) (by simp) .nil (by intro _ _ _ h; contradiction)
  exact ⟨p,ok⟩

end Inversion

variable {s t : State} {f : Nat → Nat}

theorem Promote.Emb.mu_le (h : Promote.Emb s t f) (vs : Proper s) (vt : Proper t) :
    Marked.mu s ≤ Marked.mu t := by
  obtain ⟨p,sub,nd,full,len⟩ := Inversion.max_full vs
  have small : p.map f ⊆ names t.1 := by
    intro j hj
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hj
    exact h.mem (sub hi)
  have dist : (p.map f).Nodup := List.Pairwise.map f (fun _ _ ne eq => ne (h.inj _ _ eq)) nd
  have good := full.map (f := f) (N := Inversion.mat t)
    (fun _ hi _ hj => h.matrix (sub hi) (sub hj))
  have hi := Inversion.full_mu vt good dist small
  rw [List.length_map,len] at hi
  exact Nat.le_of_succ_le_succ hi

theorem Marked.Projects.mu_le (h : Marked.Projects s t) (vs : Proper s) (vt : Proper t) :
    Marked.mu t ≤ Marked.mu s := by
  obtain ⟨_,d,_,_,m⟩ := h
  have emb : Promote.Emb t s id := by
    rw [←m.exactRows]
    exact Promote.Emb.expand vt (by rw [m.exactRows]; exact vs.1)
  exact emb.mu_le vt vs

end Qwe.Rauzy
