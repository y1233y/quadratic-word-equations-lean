import Qwe.PaperCycleBound
import Qwe.InvRank
import Qwe.MinorDelete

/-! Changes in the alternating cycle count under projection.
In the minimum-rank case every intermediate proper projection still
carrying a seven mark must attain the same extremal bound. -/
namespace Qwe.Rauzy

namespace Inversion
open Chords

theorem Full.trim {M : Matrix} {l p r : List Nat} (base : Full M p) (sym : Symm M l)
    (sub : p ⊆ l) (nd : p.Nodup) (removed : List Nat)
    (incl : ∀ i ∈ p, i ∈ r ∨ i ∈ removed) :
    ∃ q, q ⊆ r ∧ q.Nodup ∧ Full M q ∧ p.length ≤ q.length + 2*removed.length := by
  induction removed generalizing p with
  | nil =>
    exact ⟨p,fun i m => (incl i m).resolve_right List.not_mem_nil,nd,base,by simp⟩
  | cons a xs ih =>
    by_cases h : a ∈ p
    · obtain ⟨u,w,rfl⟩ := List.append_of_mem h
      have perm : (u ++ a::w).Perm (a::(u++w)) := List.perm_middle
      have dist := perm.nodup nd
      have ins : a::(u++w) ⊆ l := fun _ m => sub (perm.mem_iff.mpr m)
      obtain ⟨b,bs,bn,bf,bl⟩ := (base.perm perm).drop_one
        (fun i m j n => sym i (ins m) j (ins n)) dist
      have keep (i : Nat) (m : i ∈ b) : i ∈ r ∨ i ∈ xs := by
        have ne : i ≠ a := fun e => (List.nodup_cons.mp dist).1 (e ▸ bs m)
        simpa [ne] using incl i (perm.mem_iff.mpr (List.mem_cons_of_mem _ (bs m)))
      obtain ⟨q,qs,qn,qf,ql⟩ := ih bf (fun _ m => ins (List.mem_cons_of_mem _ (bs m))) bn keep
      refine ⟨q,qs,qn,qf,?_⟩
      rw [perm.length_eq,List.length_cons,List.length_cons]
      omega
    · have keep (i : Nat) (m : i ∈ p) : i ∈ r ∨ i ∈ xs := by
        have ne : i ≠ a := fun e => h (e ▸ m)
        simpa [ne] using incl i m
      obtain ⟨q,qs,qn,qf,ql⟩ := ih base sub nd keep
      exact ⟨q,qs,qn,qf,by rw [List.length_cons]; omega⟩

end Inversion

namespace Marked.Projects
open Inversion
variable {s t : State}

private theorem split_length (k : Nat → Bool) (l : List Nat) :
    (l.filter k).length + (l.filter fun i => !(k i)).length = l.length := by
  induction l with
  | nil => rfl
  | cons i xs ih => cases e : k i <;> simp [e] <;> omega

theorem cycle_bounds (h : Projects s t) (vs : Proper s) (vt : Proper t) :
    cycles t ≤ cycles s + (s.1.length - t.1.length) ∧
    cycles s ≤ cycles t + (s.1.length - t.1.length) := by
  have hi := h.mu_le vs vt
  obtain ⟨k,d,_,_,m⟩ := h
  have emb : Promote.Emb t s id := by
    rw [←m.exactRows]
    exact Promote.Emb.expand vt (by rw [m.exactRows]; exact vs.1)
  obtain ⟨p,sub,nd,full,len⟩ := max_full vs
  let gone := (names s.1).filter fun i => !(k i)
  have inc (i : Nat) (mi : i ∈ p) : i ∈ names t.1 ∨ i ∈ gone := by
    rw [m.left]
    cases e : k i
    · exact Or.inr (List.mem_filter.mpr ⟨sub mi,by simp [e]⟩)
    · exact Or.inl (List.mem_filter.mpr ⟨sub mi,e⟩)
  obtain ⟨q,sq,nq,fq,le⟩ := full.trim (symmetric vs) sub nd gone inc
  have fq' : Full (mat t) q :=
    fq.replace (fun _ m _ n => (emb.matrix (sq m) (sq n)).symm)
  have bound := full_mu vt fq' nq sq
  have size : t.1.length + gone.length = s.1.length := by
    have step := split_length k (names s.1)
    rw [←m.left] at step
    simpa [names,gone] using step
  rw [mu_eq vs.1 vs.2.1,mu_eq vt.1 vt.2.1] at hi
  rw [mu_eq vs.1 vs.2.1] at len
  rw [mu_eq vt.1 vt.2.1] at bound
  have := cycles_le vs
  have := cycles_le vt
  omega

theorem tree (p : Projects s t) (vs : Proper s) (vt : Proper t)
    (six : mu s = 6) (mark : seven t) :
    mu t = 6 ∧ cycles s = cycles t + (s.1.length - t.1.length) := by
  have high := Seven.marked_high vt mark
  have le := Seven.Deletion.project_mono p vs vt
  have eq : mu t = 6 := by omega
  refine ⟨eq,?_⟩
  obtain ⟨k,_,_,_,m⟩ := p
  have size : t.1.length ≤ s.1.length := by
    have aux := List.length_filter_le k (names s.1)
    rw [←m.left] at aux
    simpa [names] using aux
  rw [mu_eq vs.1 vs.2.1] at six
  rw [mu_eq vt.1 vt.2.1] at eq
  omega

end Marked.Projects
end Qwe.Rauzy
