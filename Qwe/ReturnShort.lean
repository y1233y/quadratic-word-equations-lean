import Qwe.ReturnSlots

/-! Seven bounded projections for the short cases of the induced
path lemma. The two orders below are first read at t, then restored
on s by replacing q in each row by the other head. -/
namespace Qwe.Rauzy.Return.Induced.Diagram
open Select
variable {s t : State} {d r : Bool} {j z w : Nat} {q : Nat} {K : Nat → Prop}

private theorem show_order (a : Diagram s t K r j q) (clear : ¬Small s r) (u v : List Nat)
    (len : u.length ≤ 4)
    (good : ∀ i ∈ u, K i ∨ i = j)
    (same : ∀ i, i ∈ u ↔ i ∈ v) (hitq : q ∈ u)
    (up : u.Pairwise (fun i j => pos t r i < pos t r j))
    (dn : v.Pairwise (fun i j => pos t (!r) i < pos t (!r) j)) :
    Near.code s (head s r :: u.map (put s q r))
      (head s (!r) :: v.map (put s q (!r))) ∉ Local.required := by
  have ms (i) (hi : i ∈ v) := good i ((same i).mpr hi)
  have A (b : Bool) (l : List Nat) (hl : q ∈ l) (i : Nat) :
      i ∈ head s b :: l.map (put s q b) ↔
      i = head s b ∨ i = head s (!b) ∨ (i ∈ l ∧ i ≠ q) := by
    rw [List.mem_cons,List.mem_map]
    unfold put
    constructor
    · rintro (h|⟨j,hj,eq⟩)
      · exact .inl h
      split at eq
      · exact .inr (.inl eq.symm)
      · subst j; exact .inr (.inr ⟨hj,by assumption⟩)
    · rintro (h|h|⟨m,ne⟩)
      · exact .inl h
      · exact .inr ⟨_,hl,by simp [h]⟩
      · exact .inr ⟨i,m,ite_eq_right ne⟩
  have left := a.ordered r good up
  have right := a.ordered (!r) ms dn
  have both : ∀ i, i ∈ head s r :: u.map (put s q r) ↔
      i ∈ head s (!r) :: v.map (put s q (!r)) := by
    intro i
    rw [A _ _ hitq,A _ _ ((same _).mp hitq),Bool.not_not,same]
    exact or_left_comm
  have nd := left.imp (S := (· ≠ ·)) (fun {i j} lt eq => by subst j; omega)
  have nd' := right.imp (S := (· ≠ ·)) (fun {i j} lt eq => by subst j; omega)
  intro listed
  refine clear ⟨_,_,by simp; omega,(List.perm_ext_iff_of_nodup nd nd').mpr both,
    ?_,rfl,rfl,left,right,listed,Local.allPass _ listed⟩
  · intro i hi
    rcases (A _ _ hitq i).mp hi with rfl|rfl|⟨m,ne⟩
    · exact head_mem a.start _
    · exact head_mem a.start _
    · exact a.stays (good _ m) ne

private theorem apart (a : Diagram s t K r j q) (b) (h : K z ∨ z = j)
    (ne : z ≠ q) : head s b ≠ z :=
  fun eq => by have := a.starts b h ne; rw [eq] at this; omega

theorem test_across (a : Diagram s t K r j q) (clear : ¬Small s r) (aw : K w) (nw : w ≠ q)
    (qju : pos t r q < pos t r j)
    (jwu : pos t r j < pos t r w)
    (wqd : pos t (!r) w < pos t (!r) q)
    (qjd : pos t (!r) q < pos t (!r) j) : False := by
  have x := a.head_neg r
  have y := a.head_neg (!r)
  have i := a.j_neg
  have vw := a.positive aw nw
  unfold Select.Neg at x y i
  unfold Positive at vw
  have fail := show_order a clear [q,j,w] [w,q,j]
    (by simp) (by simp [a.selected,aw]) (by simp; grind) (by simp)
    (by simp [List.pairwise_cons]; omega) (by simp [List.pairwise_cons]; omega)
  simp [put,Near.code,List.idxOf_cons,a.j_ne,x,y,i,vw,nw,
    mixed a.start r,
    a.apart r (.inr rfl) a.j_ne,
    a.apart r (.inl aw) nw,
    a.apart (!r) (.inr rfl) a.j_ne,
    a.apart (!r) (.inl aw) nw,
    a.orders.ne aw] at fail
  exact fail (by decide +kernel)

theorem test_one (a : Diagram s t K r j q) (clear : ¬Small s r) (az : K z) (nz : z ≠ q) (aw : K w) (nw : w ≠ q) (zw : z ≠ w)
    (zqu : pos t r z < pos t r q)
    (qju : pos t r q < pos t r j)
    (jwu : pos t r j < pos t r w)
    (qzd : pos t (!r) q < pos t (!r) z)
    (zwd : pos t (!r) z < pos t (!r) w)
    (wjd : pos t (!r) w < pos t (!r) j) : False := by
  have x := a.head_neg r
  have y := a.head_neg (!r)
  have i := a.j_neg
  have vz := a.positive az nz
  have vw := a.positive aw nw
  unfold Select.Neg at x y i
  unfold Positive at vz vw
  have fail := show_order a clear [z,q,j,w] [q,z,w,j]
    (by simp) (by simp [a.selected,aw,az]) (by simp; grind) (by simp)
    (by simp [List.pairwise_cons]; omega) (by simp [List.pairwise_cons]; omega)
  simp [put,Near.code,List.idxOf_cons,a.j_ne,x,y,i,vz,nz,vw,nw,
    a.apart r (.inl az) nz,
    mixed a.start r,
    a.apart r (.inr rfl) a.j_ne,
    a.apart r (.inl aw) nw,
    (a.apart (!r) (.inl az) nz).symm,
    (a.orders.ne az).symm,
    zw,
    a.apart (!r) (.inr rfl) a.j_ne,
    a.apart (!r) (.inl aw) nw,
    a.orders.ne aw] at fail
  exact fail (by decide +kernel)

theorem test_two (a : Diagram s t K r j q) (clear : ¬Small s r) (az : K z) (nz : z ≠ q) (aw : K w) (nw : w ≠ q) (zw : z ≠ w)
    (zqu : pos t r z < pos t r q)
    (qju : pos t r q < pos t r j)
    (jwu : pos t r j < pos t r w)
    (qwd : pos t (!r) q < pos t (!r) w)
    (wzd : pos t (!r) w < pos t (!r) z)
    (zjd : pos t (!r) z < pos t (!r) j) : False := by
  have x := a.head_neg r
  have y := a.head_neg (!r)
  have i := a.j_neg
  have vz := a.positive az nz
  have vw := a.positive aw nw
  unfold Select.Neg at x y i
  unfold Positive at vz vw
  have fail := show_order a clear [z,q,j,w] [q,w,z,j]
    (by simp) (by simp [a.selected,aw,az]) (by simp; grind) (by simp)
    (by simp [List.pairwise_cons]; omega) (by simp [List.pairwise_cons]; omega)
  simp [put,Near.code,List.idxOf_cons,a.j_ne,x,y,i,vz,nz,vw,nw,
    a.apart r (.inl az) nz,
    mixed a.start r,
    a.apart r (.inr rfl) a.j_ne,
    a.apart r (.inl aw) nw,
    (a.apart (!r) (.inl az) nz).symm,
    (a.orders.ne az).symm,
    zw,
    a.apart (!r) (.inr rfl) a.j_ne,
    a.apart (!r) (.inl aw) nw,
    a.orders.ne aw] at fail
  exact fail (by decide +kernel)

theorem test_three (a : Diagram s t K r j q) (clear : ¬Small s r) (az : K z) (nz : z ≠ q) (aw : K w) (nw : w ≠ q) (zw : z ≠ w)
    (qzu : pos t r q < pos t r z)
    (zju : pos t r z < pos t r j)
    (jwu : pos t r j < pos t r w)
    (zqd : pos t (!r) z < pos t (!r) q)
    (qwd : pos t (!r) q < pos t (!r) w)
    (wjd : pos t (!r) w < pos t (!r) j) : False := by
  have x := a.head_neg r
  have y := a.head_neg (!r)
  have i := a.j_neg
  have vz := a.positive az nz
  have vw := a.positive aw nw
  unfold Select.Neg at x y i
  unfold Positive at vz vw
  have fail := show_order a clear [q,z,j,w] [z,q,w,j]
    (by simp) (by simp [a.selected,aw,az]) (by simp; grind) (by simp)
    (by simp [List.pairwise_cons]; omega) (by simp [List.pairwise_cons]; omega)
  simp [put,Near.code,List.idxOf_cons,a.j_ne,x,y,i,vz,nz,vw,nw,
    mixed a.start r,
    a.apart r (.inl az) nz,
    a.apart r (.inr rfl) a.j_ne,
    a.apart r (.inl aw) nw,
    a.apart (!r) (.inl az) nz,
    a.apart (!r) (.inr rfl) a.j_ne,
    a.apart (!r) (.inl aw) nw,
    (a.orders.ne az).symm,
    zw,
    a.orders.ne aw] at fail
  exact fail (by decide +kernel)

theorem test_four (a : Diagram s t K r j q) (clear : ¬Small s r) (aw : K w) (nw : w ≠ q) (az : K z) (nz : z ≠ q) (zw : z ≠ w)
    (wzu : pos t r w < pos t r z)
    (zju : pos t r z < pos t r j)
    (jqu : pos t r j < pos t r q)
    (zqd : pos t (!r) z < pos t (!r) q)
    (qwd : pos t (!r) q < pos t (!r) w)
    (wjd : pos t (!r) w < pos t (!r) j) : False := by
  have x := a.head_neg r
  have y := a.head_neg (!r)
  have i := a.j_neg
  have vw := a.positive aw nw
  have vz := a.positive az nz
  unfold Select.Neg at x y i
  unfold Positive at vw vz
  have fail := show_order a clear [w,z,j,q] [z,q,w,j]
    (by simp) (by simp [a.selected,aw,az]) (by simp; grind) (by simp)
    (by simp [List.pairwise_cons]; omega) (by simp [List.pairwise_cons]; omega)
  simp [put,Near.code,List.idxOf_cons,a.j_ne,x,y,i,vw,nw,vz,nz,
    a.apart r (.inl aw) nw,
    a.apart r (.inl az) nz,
    a.apart r (.inr rfl) a.j_ne,
    mixed a.start r,
    zw.symm,
    (a.orders.ne aw).symm,
    (a.apart (!r) (.inl aw) nw).symm,
    (a.orders.ne az).symm,
    (a.apart (!r) (.inl az) nz).symm,
    (a.apart (!r) (.inr rfl) a.j_ne).symm] at fail
  exact fail (by decide +kernel)

theorem test_five (a : Diagram s t K r j q) (clear : ¬Small s r) (aw : K w) (nw : w ≠ q) (az : K z) (nz : z ≠ q) (zw : z ≠ w)
    (wju : pos t r w < pos t r j)
    (jzu : pos t r j < pos t r z)
    (zqu : pos t r z < pos t r q)
    (zqd : pos t (!r) z < pos t (!r) q)
    (qwd : pos t (!r) q < pos t (!r) w)
    (wjd : pos t (!r) w < pos t (!r) j) : False := by
  have x := a.head_neg r
  have y := a.head_neg (!r)
  have i := a.j_neg
  have vw := a.positive aw nw
  have vz := a.positive az nz
  unfold Select.Neg at x y i
  unfold Positive at vw vz
  have fail := show_order a clear [w,j,z,q] [z,q,w,j]
    (by simp) (by simp [a.selected,aw,az]) (by simp; grind) (by simp)
    (by simp [List.pairwise_cons]; omega) (by simp [List.pairwise_cons]; omega)
  simp [put,Near.code,List.idxOf_cons,a.j_ne,x,y,i,vw,nw,vz,nz,
    a.apart r (.inl aw) nw,
    a.apart r (.inr rfl) a.j_ne,
    a.apart r (.inl az) nz,
    mixed a.start r,
    (a.orders.ne aw).symm,
    zw.symm,
    (a.apart (!r) (.inl aw) nw).symm,
    a.orders.ne az,
    (a.apart (!r) (.inr rfl) a.j_ne).symm,
    (a.apart (!r) (.inl az) nz).symm] at fail
  exact fail (by decide +kernel)

theorem test_six (a : Diagram s t K r j q) (clear : ¬Small s r) (aw : K w) (nw : w ≠ q) (az : K z) (nz : z ≠ q) (zw : z ≠ w)
    (wju : pos t r w < pos t r j)
    (jqu : pos t r j < pos t r q)
    (qzu : pos t r q < pos t r z)
    (zqd : pos t (!r) z < pos t (!r) q)
    (qwd : pos t (!r) q < pos t (!r) w)
    (wjd : pos t (!r) w < pos t (!r) j) : False := by
  have x := a.head_neg r
  have y := a.head_neg (!r)
  have i := a.j_neg
  have vw := a.positive aw nw
  have vz := a.positive az nz
  unfold Select.Neg at x y i
  unfold Positive at vw vz
  have fail := show_order a clear [w,j,q,z] [z,q,w,j]
    (by simp) (by simp [a.selected,aw,az]) (by simp; grind) (by simp)
    (by simp [List.pairwise_cons]; omega) (by simp [List.pairwise_cons]; omega)
  simp [put,Near.code,List.idxOf_cons,a.j_ne,x,y,i,vw,nw,vz,nz,
    a.apart r (.inl aw) nw,
    a.apart r (.inr rfl) a.j_ne,
    mixed a.start r,
    a.apart r (.inl az) nz,
    (a.orders.ne aw).symm,
    (a.apart (!r) (.inl aw) nw).symm,
    zw.symm,
    (a.apart (!r) (.inr rfl) a.j_ne).symm,
    a.orders.ne az,
    a.apart (!r) (.inl az) nz] at fail
  exact fail (by decide +kernel)

end Qwe.Rauzy.Return.Induced.Diagram
