import Qwe.EndpointRoute

/-! Prescribed endpoints. The weight subtraction bound applies to the
route reconstructed from a short solution of the two tagged equations.
The shortened untagged path retains both original endpoints. -/
namespace Qwe.Endpoint
open Runs Bound
variable {s t : Pair} {p : Pads} {labels : List Sym} {N L : Nat} {a : Eqn} {r : Prev}

theorem Guided.finish (g : Guided labels s t p) (cap : size (erase s) ≤ N)
    (bound : ∀ x ∈ labels, bits (Endpoint.wt p x) ≤ L)
    (pend : Pending labels r a (erase s)) :
    ∃ k c, Path k a (erase t) ∧ k ≤ N * c ∧
      c + lastBits r (Endpoint.wt p) ≤
        active r + first r + L + 2 * potential labels (Endpoint.wt p) := by
  induction g generalizing r a with
  | @done s p =>
    obtain ⟨k,cost,path⟩ := pend.flush cap
    refine ⟨k,active r,path,cost,?_⟩
    have last : lastBits r (Endpoint.wt p) ≤ L := by
      cases r with
      | none => exact Nat.zero_le _
      | some m => exact bound m.winner pend.1
    omega
  | @step s f t p q m tr step sub _ ih =>
    have nb : ∀ x ∈ labels, bits (Endpoint.wt q x) ≤ L :=
      fun x hx => Nat.le_trans (bits_mono (sub.mono x)) (bound x hx)
    have nextCap : size (erase f) ≤ N := tr.same ▸ cap
    have tax := charge (pend.follows step) sub
    by_cases stay : newRun r m = 0
    · obtain ⟨k,c,path,cost,pay⟩ := ih nextCap nb (pend.extend step stay)
      refine ⟨k,c,path,cost,?_⟩
      have act : active r = 1 := by
        cases r <;> simp_all only [active,newRun,Nat.one_ne_zero]
      simp only [active,first,lastBits] at pay
      omega
    · obtain ⟨j,hj,old⟩ := pend.flush cap
      obtain ⟨k,c,path,cost,pay⟩ := ih nextCap nb (step.start sub.active)
      refine ⟨j+k,active r+c,old.join path,?_,?_⟩
      · rw [Nat.mul_add]; omega
      · simp only [active,first,lastBits] at pay
        omega

theorem Guided.shorten (g : Guided labels s t p) (len : labels.length = N)
    (cap : size (erase s) ≤ N) (bound : ∀ x, Endpoint.wt p x < 2^L) :
    ∃ k ≤ N * (1 + L + 2 * (N * L)), Path k (erase s) (erase t) := by
  have nb : ∀ x ∈ labels, bits (Endpoint.wt p x) ≤ L :=
    fun x _ => (bits_le_iff _ _).mpr (bound x)
  obtain ⟨k,c,path,cost,pay⟩ := g.finish (a := erase s) (r := none) cap nb rfl
  have pot := potential_le nb
  rw [len] at pot
  simp only [lastBits,first,active] at pay
  exact ⟨k,Nat.le_trans cost (Nat.mul_le_mul_left _ (by omega)),path⟩

private theorem power (a : Nat) (n : 0 < N) :
    N * (1 + a*N^13 + 2*(N*(a*N^13))) ≤ (1+3*a)*N^15 := by
  have j : 1 ≤ N^14 := Nat.pow_pos n
  have h : a*N^13 ≤ a*N^14 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right n (by decide))
  have e : N*(a*N^13) = a*N^14 := by rw [Nat.pow_succ N 13]; ac_rfl
  rw [Nat.pow_succ N 14,←Nat.mul_assoc (1+3*a),Nat.mul_comm _ N, e]
  apply Nat.mul_le_mul_left
  rw [Nat.add_mul,Nat.one_mul,Nat.mul_assoc]
  omega

/-- No satisfiability requirement on either endpoint. -/
theorem lemma8 {C : Nat} (short : SystemBound C 13) : SegmentBound (1+3*(C*7^13+2)) 15 := by
  intro e f _ path
  obtain ⟨s,t,rfl,rfl,nd,route⟩ := carry path
  by_cases empty : size (erase s) = 0
  · have both : size (erase t) = 0 := (size_perm route.perm).symm.trans empty
    have eq : erase s = erase t := by
      simp [size,erase] at empty both
      simp [erase,empty,both]
    rw [eq]
    exact ⟨0,Nat.zero_le _,.nil _⟩
  have pos := Nat.pos_of_ne_zero empty
  obtain ⟨p,w,h,wt⟩ := shrink short route.perm pos route.realize
  have guided := guide nd route.perm (List.Subset.refl _) h
  have total : ((flat s).map Prod.fst).length = size (erase s) := by simp [size,erase,flat]
  obtain ⟨k,cost,pth⟩ := guided.shorten total (Nat.le_refl _) wt
  exact ⟨k,Nat.le_trans cost (power _ pos),pth⟩

end Qwe.Endpoint
