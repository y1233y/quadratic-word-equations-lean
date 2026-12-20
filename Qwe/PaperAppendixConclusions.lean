import Qwe.PaperAppendixPotential
import Qwe.PaperPaths
import Qwe.DualFinite

/-!
Appendix B, Theorem 40. Reuse the tagged endpoint system of §3.2
with the fourth-power bound. The proof of the accepting bound is
uniform in the exponent.
-/
namespace Qwe.Endpoint
open Encoding

theorem shrink_four {s t : Pair} {C : Nat} (short : SystemBound C 4)
    (perm : (flat s).Perm (flat t)) (pos : 0 < size (erase s))
    (sat : ∃ p w, Holds s t p w) :
    ∃ p w, Holds s t p w ∧ ∀ a, wt p a < 2 ^ ((C * 7^4 + 2) * size (erase s)^4) := by
  obtain ⟨h,sol,cap⟩ := short _ (system_quad s t) (system_iff.mpr sat)
  refine ⟨_,_,system_solves.mp sol,fun a => ?_⟩
  have b := Nat.le_trans (pad_length h a) cap
  have e := Nat.mul_le_mul_left C (Nat.pow_le_pow_left (system_size_le perm pos) 4)
  rw [Nat.mul_pow,←Nat.mul_assoc] at e
  have p := Nat.pow_pos (n := 4) pos
  have grow : C * sysSize (system s t)^4 + 1 + 1 ≤ (C * 7^4 + 2) * size (erase s)^4 := by
    rw [Nat.add_mul]; omega
  apply Nat.lt_of_lt_of_le _ (Nat.pow_le_pow_right (by decide : 0 < 2) grow)
  rw [Nat.pow_succ,Nat.pow_succ]
  have z := Nat.pow_pos (n := C * sysSize (system s t)^4) (by decide : 0 < 2)
  unfold wt
  omega

end Qwe.Endpoint

namespace Qwe.Paper.Appendix
open Runs Bound Endpoint
variable {xs : List Sym} {N L : Nat}

private theorem alphabet (l : List Sym) :
    ∃ xs : List Sym, xs.Nodup ∧ xs.length ≤ l.length ∧ (∀ x, x ∈ xs ↔ x ∈ l) := by
  induction l with
  | nil => exact ⟨[],.nil,Nat.le_refl _,fun _ => Iff.rfl⟩
  | cons x l ih =>
    obtain ⟨xs,nd,le,mem⟩ := ih
    by_cases had : x ∈ xs
    · refine ⟨xs,nd,by simp; omega,?_⟩
      intro y
      rw [List.mem_cons,←mem y]
      exact ⟨Or.inr,fun h => h.elim (fun eq => eq.symm ▸ had) id⟩
    exact ⟨x :: xs,List.nodup_cons.mpr ⟨had,nd⟩,Nat.succ_le_succ le,
      fun y => by rw [List.mem_cons,List.mem_cons,mem]⟩

private theorem prescribed_bound {s t : Pair} {d : Pads} (g : Guided xs s t d)
    (nd : xs.Nodup) (len : xs.length ≤ N) (cap : size (Endpoint.erase s) ≤ N)
    (bound : ∀ x, Endpoint.wt d x < 2^L) :
    ∃ k ≤ N * (1 + L + 2 * (N * L)), Path k (Endpoint.erase s) (Endpoint.erase t) := by
  obtain ⟨ms,z,k,seg,path,cost⟩ := prescribed g cap (p := none) (a := Endpoint.erase s) rfl
  have nb : ∀ x ∈ xs, bits (Endpoint.wt d x) ≤ L :=
    fun x _ => (bits_le_iff _ _).mpr (bound x)
  have runsBound := RunCount.lemma9 seg nd nb
  have pot := Nat.le_trans (potential_le nb) (Nat.mul_le_mul_right L len)
  simp only [active,Nat.zero_add] at cost
  unfold runs at runsBound
  exact ⟨k,Nat.le_trans cost (Nat.mul_le_mul_left N (by omega)),path⟩

private theorem power (a : Nat) (n : 0 < N) :
    N * (1 + a*N^4 + 2*(N*(a*N^4))) ≤ (1+3*a)*N^6 := by
  have j : 1 ≤ N^5 := Nat.pow_pos n
  have h : a*N^4 ≤ a*N^5 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right n (by decide))
  have e : N*(a*N^4) = a*N^5 := by rw [Nat.pow_succ N 4]; ac_rfl
  rw [Nat.pow_succ N 5,←Nat.mul_assoc (1+3*a),Nat.mul_comm _ N, e]
  apply Nat.mul_le_mul_left
  rw [Nat.add_mul,Nat.one_mul,Nat.mul_assoc]
  omega

/-- No satisfiability requirement on either endpoint. -/
theorem segment_bound {C : Nat} (short : SystemBound C 4) : SegmentBound (1+3*(C*7^4+2)) 6 := by
  intro e f _ path
  obtain ⟨s,t,rfl,rfl,nd,route⟩ := carry path
  by_cases empty : size (Endpoint.erase s) = 0
  · have both : size (Endpoint.erase t) = 0 := (size_perm route.perm).symm.trans empty
    have eq : Endpoint.erase s = Endpoint.erase t := by
      simp [size,Endpoint.erase] at empty both
      simp [Endpoint.erase,empty,both]
    rw [eq]
    exact ⟨0,Nat.zero_le _,.nil _⟩
  have pos := Nat.pos_of_ne_zero empty
  obtain ⟨p,w,h,wt⟩ := shrink_four short route.perm pos route.realize
  obtain ⟨xs,nodup,len,mem⟩ := alphabet ((flat s).map Prod.fst)
  have guided := guide nd route.perm (labels := xs) (fun {x} m => (mem x).mpr m) h
  have total : ((flat s).map Prod.fst).length = size (Endpoint.erase s) := by simp [size,Endpoint.erase,flat]
  obtain ⟨k,cost,pth⟩ := prescribed_bound guided nodup (Nat.le_trans len (Nat.le_of_eq total)) (Nat.le_refl _) wt
  exact ⟨k,Nat.le_trans cost (power _ pos),pth⟩


variable {D : Nat}

def AlphabetBound : Prop :=
  ∃ C : Nat, ∀ (A : List Nat) (s : System), (∀ e ∈ s, AlphabetOn A e) → sysQuad s →
    (∃ h, sysSolves h s ∧ ∀ x c, c ∈ h x → c ∈ A) →
      ∃ h, sysSolves h s ∧ (∀ x c, c ∈ h x → c ∈ A) ∧
        common h s ≤ 2 ^ (C * sysSize s ^ 4)

/-- All three bounds, with the original alphabet in the first one. -/
def Theorem40 : Prop :=
  AlphabetBound ∧ (∃ C, DiameterBound C 7) ∧ (∃ C, AcceptBound C 6)

theorem theorem40_from_system (b : SystemBound D 4) : Theorem40 := by
  refine ⟨⟨D,?_⟩,⟨_,sharper_diameter_reduction (segment_bound b)⟩,⟨_,accepting b⟩⟩
  rintro A s alph quad ⟨f,sol,_⟩
  obtain ⟨h,a,l⟩ := b _ quad ⟨f,sol⟩
  obtain ⟨q,k⟩ := common_restrict A s h alph a
  exact ⟨_,q,fun _ _ hit => of_decide_eq_true (List.mem_filter.mp hit).2,Nat.le_trans k l⟩

end Qwe.Paper.Appendix
