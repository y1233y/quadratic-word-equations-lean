import Qwe.PaperRunCount
import Qwe.EndpointBound

/-! Lemmas 7 and 8. Cut the path at every decrease of size. Record the
moves of each segment before any complete rotations are removed. The
shortened path is a separate witness, with no valuation attached. -/
namespace Qwe.Paper
open Runs Bound
variable {e f a : Eqn} {xs : List Sym} {h : Val}
  {p : Prev} {N L : Nat} {q r : Weights Sym} {ss : List (List (Move Sym))}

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

private theorem changes (t : Trace xs q ss r) (nd : xs.Nodup)
    (cap : ∀ x ∈ xs, bits (q x) ≤ L) :
    totalRuns ss + 2 * potential xs r ≤ ss.length * (1+L) + 2 * potential xs q := by
  induction t with
  | nil => simp [totalRuns]
  | @cons q s r t ss z seg le _ ih =>
    have one := RunCount.lemma9 seg nd cap
    have low := potential_mono xs le
    have decr := potential_mono xs seg.mono
    have rest := ih (fun x m => Nat.le_trans
      (bits_mono (Nat.le_trans (le x) (seg.mono x))) (cap x m))
    rw [List.length_cons,Nat.succ_mul ss.length]
    change runs s + totalRuns ss + 2 * potential xs z ≤ _
    omega

/-- Every strict decrease of size separates two segments, possibly empty.
Only the strict steps are charged outside the runs. -/
theorem segments (tr : FollowPath h e) (quad : Quadratic e)
    (cap : size e ≤ N) (cov : Covers xs e) (pend : Pending xs p a e) :
    ∃ ms w t ss z k, Segment xs p (wt h) ms w ∧ (∀ x, t x ≤ w x) ∧
      Trace xs t ss z ∧ ss.length ≤ size e ∧ Path k a ([],[]) ∧
      k ≤ N * (active p + countFrom p ms + totalRuns ss) + size e := by
  induction tr using FollowPath.steps generalizing p a with
  | done h =>
    obtain ⟨k,cost,path⟩ := pend.flush cap
    exact ⟨[],wt h,wt h,[],wt h,k,.nil,fun _ => Nat.le_refl _,.nil,Nat.zero_le _,path,
      by simpa [totalRuns,countFrom,size] using cost⟩
  | @next h g e f _ _ step good _ ih =>
    have le := step.size_le quad
    have rest := fun {u b} (r : Pending xs u b f) =>
      ih (step.quadratic quad) (Nat.le_trans le cap) (cov.step step quad) r
    by_cases same : size f = size e
    · obtain ⟨m,s,sub⟩ := single_of_good good cov same
      have follows := pend.follows s
      by_cases stay : newRun p m = 0
      · obtain ⟨ms,w,t,ss,z,k,seg,hlo,trace,bnd,path,cost⟩ := rest (pend.extend s stay)
        refine ⟨m::ms,w,t,ss,z,k,.cons follows sub seg,hlo,trace,by omega,path,?_⟩
        have act : active p = 1 := by cases p <;> simp_all only [active,newRun,Nat.one_ne_zero]
        rw [act,countFrom,stay,Nat.zero_add,←same]
        exact cost
      · obtain ⟨j,hj,old⟩ := pend.flush cap
        obtain ⟨ms,w,t,ss,z,k,seg,hlo,trace,bnd,path,cost⟩ := rest (s.start sub.active)
        refine ⟨m::ms,w,t,ss,z,j+k,.cons follows sub seg,hlo,trace,by omega,old.join path,?_⟩
        have new : newRun p m = 1 := by
          cases p with
          | none => rfl
          | some p => simp only [newRun] at stay ⊢; split <;> simp_all
        rw [countFrom,new,Nat.add_assoc (active p),Nat.mul_add]
        simp only [active,same] at cost
        omega
    · obtain ⟨j,hj,old⟩ := pend.flush cap
      obtain ⟨ms,w,t,ss,z,k,seg,hlo,trace,bnd,path,cost⟩ := rest (u := none) (b := f) rfl
      refine ⟨[],wt h,wt g,ms::ss,z,j+(k+1),.nil,good.nonincreasing,
        .cons seg hlo trace,by rw [List.length_cons]; omega,old.join (.cons step path),?_⟩
      simp only [active,Nat.zero_add] at cost
      simp only [countFrom,Nat.add_zero,Nat.mul_add]
      change _ ≤ _ + N * (countFrom none ms + totalRuns ss) + size e
      omega

theorem lemma7 (quad : Quadratic e) (s : Solves h e) (lp : 1 ≤ L)
    (short : ∀ x, 0 < occ x e.1 + occ x e.2 → (h x).length < 2 ^ L) :
    ∃ k, k ≤ 7 * size e ^ 2 * L ∧ Path k e ([], []) := by
  by_cases hz : size e = 0
  · obtain ⟨u,v⟩ := e
    simp [size] at hz
    rw [hz.1,hz.2]
    exact ⟨0,Nat.zero_le _,.nil _⟩
  let N := size e
  have np : 1 ≤ N := Nat.pos_of_ne_zero hz
  obtain ⟨xs,nd,hl,mem⟩ := alphabet (e.1 ++ e.2)
  rw [List.length_append] at hl
  change xs.length ≤ N at hl
  have cov : Covers xs e := fun i m => (mem _).mpr (initial_cover e i m)
  have b : ∀ x ∈ xs, bits (wt h x) ≤ L := by
    intro x hx
    cases x with
    | con a => exact Nat.le_trans ((bits_le_iff 1 1).mpr (by decide)) lp
    | var i =>
      have pos := occ_of_mem ((mem _).mp hx)
      rw [occ_append] at pos
      exact (bits_le_iff _ _).mpr (short i pos)
  obtain ⟨ms,w,t,ss,z,k,seg,hlo,tr,bnd,path,cost⟩ :=
    segments (follow_solution s) quad (Nat.le_refl N) cov (p := none) (a := e) rfl
  have full : Trace xs (wt h) (ms::ss) z := .cons seg hlo tr
  have pay := changes full nd b
  have pot := Nat.le_trans (potential_le b) (Nat.mul_le_mul_right L hl)
  have count := Nat.mul_le_mul_right (1+L) (Nat.succ_le_succ bnd)
  let c := totalRuns (ms::ss)
  simp only [active,Nat.zero_add] at cost
  change k ≤ N * c + N at cost
  change c + _ ≤ (ss.length+1)*(1+L) + _ at pay
  change (ss.length+1)*(1+L) ≤ (N+1)*(1+L) at count
  have prod := Nat.mul_le_mul (show N + 1 ≤ N + N by omega) (show 1 + L ≤ L + L by omega)
  rw [Nat.add_mul N N, Nat.mul_add N L L] at prod
  have six : c ≤ 6 * (N * L) := by omega
  have many := Nat.mul_le_mul_left N six
  rw [← Nat.mul_assoc N 6, Nat.mul_comm N 6, Nat.mul_assoc] at many
  have hn := Nat.mul_le_mul_left N (show 1 ≤ N * L from Nat.mul_le_mul np lp)
  rw [Nat.mul_one] at hn
  refine ⟨k,?_,path⟩
  have ans : k ≤ 7 * (N * (N * L)) := by omega
  simpa only [N, Nat.pow_two, Nat.mul_assoc] using ans

theorem accepting {C p : Nat} (short : SystemBound C p) :
    AcceptBound (7 * (C * 2^p + 1)) (p+2) := by
  rintro e q ⟨h,sol⟩
  by_cases hz : size e = 0
  · have ee : e = ([],[]) := by
      obtain ⟨u,v⟩ := e
      simp [size] at hz
      simp [hz]
    subst e
    exact ⟨0,Nat.zero_le _, .nil _⟩
  have single : sysQuad [e] := by
    intro i
    simpa [sysOcc] using q i
  obtain ⟨g,sg,b⟩ := short [e] single ⟨h,by simp [sysSolves,sol]⟩
  have gs := sg e (by simp)
  simp only [common,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero] at b
  let L := C * sysSize [e] ^ p + 1
  have ll : (eval g e.1).length < 2^L := by
    unfold L
    rw [Nat.pow_succ]
    have : 0 < 2 ^ (C * sysSize [e] ^ p) := Nat.pow_pos (by decide)
    omega
  obtain ⟨k,hk,path⟩ := lemma7 q gs (L := L) (Nat.succ_pos _)
    (fun x hx => Nat.lt_of_le_of_lt (image_le_common gs x hx) ll)
  have one : 1 ≤ size e ^ p := Nat.pow_pos (Nat.pos_of_ne_zero hz)
  have sz : sysSize [e] ≤ 2 * size e := by simp [sysSize]; omega
  have cap : L ≤ (C * 2^p + 1) * size e ^ p := by
    have a := Nat.mul_le_mul_left C (Nat.pow_le_pow_left sz p)
    rw [Nat.mul_pow, ← Nat.mul_assoc] at a
    rw [Nat.add_mul, Nat.one_mul]
    exact Nat.add_le_add a one
  refine ⟨k, Nat.le_trans hk ?_,path⟩
  have more := Nat.mul_le_mul_left (7 * size e ^ 2) cap
  rw [Nat.pow_add]
  exact Nat.le_trans more (by apply Nat.le_of_eq; ac_rfl)


open Endpoint

/-- The labels of the moves and their weights are read on the guided
path. Run shortening only uses the untagged equations. -/
theorem prescribed {s t : Pair} {d : Pads} (g : Guided xs s t d)
    (cap : size (Endpoint.erase s) ≤ N) (pend : Pending xs p a (Endpoint.erase s)) :
    ∃ ms z k, Segment xs p (Endpoint.wt d) ms z ∧
      Path k a (Endpoint.erase t) ∧ k ≤ N * (active p + countFrom p ms) := by
  induction g generalizing p a with
  | done =>
    obtain ⟨k,cost,path⟩ := pend.flush cap
    exact ⟨[],_,k,.nil,path,cost⟩
  | @step s f t d v m tr step sub _ ih =>
    have next : size (Endpoint.erase f) ≤ N := tr.same ▸ cap
    have follows := pend.follows step
    by_cases stay : newRun p m = 0
    · obtain ⟨ms,z,k,seg,path,cost⟩ := ih next (pend.extend step stay)
      refine ⟨m::ms,z,k,.cons follows sub seg,path,?_⟩
      have act : active p = 1 := by cases p <;> simp_all only [active,newRun,Nat.one_ne_zero]
      rw [act,countFrom,stay,Nat.zero_add]
      exact cost
    · obtain ⟨j,hj,old⟩ := pend.flush cap
      obtain ⟨ms,z,k,seg,path,cost⟩ := ih next (step.start sub.active)
      refine ⟨m::ms,z,j+k,.cons follows sub seg,old.join path,?_⟩
      have new : newRun p m = 1 := by
        cases p with
        | none => rfl
        | some p => simp only [newRun] at stay ⊢; split <;> simp_all
      rw [countFrom,new,Nat.mul_add]
      exact Nat.add_le_add hj cost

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
  by_cases empty : size (Endpoint.erase s) = 0
  · have both : size (Endpoint.erase t) = 0 := (size_perm route.perm).symm.trans empty
    have eq : Endpoint.erase s = Endpoint.erase t := by
      simp [size,Endpoint.erase] at empty both
      simp [Endpoint.erase,empty,both]
    rw [eq]
    exact ⟨0,Nat.zero_le _,.nil _⟩
  have pos := Nat.pos_of_ne_zero empty
  obtain ⟨p,w,h,wt⟩ := shrink short route.perm pos route.realize
  obtain ⟨xs,nodup,len,mem⟩ := alphabet ((flat s).map Prod.fst)
  have guided := guide nd route.perm (labels := xs) (fun {x} m => (mem x).mpr m) h
  have total : ((flat s).map Prod.fst).length = size (Endpoint.erase s) := by simp [size,Endpoint.erase,flat]
  obtain ⟨k,cost,pth⟩ := prescribed_bound guided nodup (Nat.le_trans len (Nat.le_of_eq total)) (Nat.le_refl _) wt
  exact ⟨k,Nat.le_trans cost (power _ pos),pth⟩

end Qwe.Paper
