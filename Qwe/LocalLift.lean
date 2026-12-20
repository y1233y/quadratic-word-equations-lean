import Qwe.PaperFiveTails

/-! Turn the 71 normalized checks into actual paths on arbitrary
larger labelled states. The two tests do not require the projected
target to be irreducible. -/
namespace Qwe.Rauzy.Near
open Marked Promote Finite Select Inversion
variable {p w : Local.Row} {s t : State} {a b : Nat}

def activeAt (s : State) (i j e : Nat) :=
  Check.shape s i j && Check.extra s i j e &&
  (decide (U s e < U s (Y s)) || decide (V s e < V s (X s))) &&
  Check.nonsingular (mat s) [X s,Y s,i,j,e]

theorem activeAt_ok {i j e : Nat} (h : activeAt s i j e = true) : ActiveFive s := by
  simp only [activeAt,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨x,y⟩,z⟩,full⟩ := h
  obtain ⟨o,ne,ne'⟩ := Check.extra_ok y
  exact ⟨i,j,e,Check.shape_ok x,o,⟨o.1,fun n => z.elim n.2.1 n.2.2⟩,ne,ne',
    Check.nonsingular_ok full⟩

def test (c : Local.Cert) : Bool :=
  match c.evidence with
  | .roundTrip _ => true
  | .oneWay _ =>
    let s := state c.via
    Local.irreducible c.via && c.keep.any fun i => c.keep.any fun j =>
      Check.shape s i j && c.keep.any fun e => activeAt s i j e

set_option maxHeartbeats 48000000 in
set_option maxRecDepth 16384 in
theorem full_checks : Local.witnesses.all test = true := by decide +kernel

def Forward (p : Local.Row) : Prop :=
  ∃ q d, Proper (state q) ∧ ActiveFive (state q) ∧ Local.Path q d p ∧ d ≤ 12

def Loop (p : Local.Row) : Prop :=
  Valid (state p) ∧ p.length ≤ 7 ∧ ∃ q k d, Local.Path p k q ∧ Local.Path q d p ∧
    VisibleP (state q)

theorem classify (req : p ∈ Local.required) : Loop p ∨ Forward p := by
  have h := List.all_eq_true.mp Local.coverage p req
  obtain ⟨c,mem,rfl⟩ := List.mem_map.mp (show p ∈ Local.inputs by simpa using h)
  have checked := List.all_eq_true.mp Local.verified c mem
  have extra := List.all_eq_true.mp full_checks c mem
  rcases c with ⟨p,w,k,b,f⟩
  simp only [Local.check,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at checked
  obtain ⟨⟨⟨⟨⟨⟨vp,len⟩,vw⟩,_⟩,cap⟩,back⟩,rest⟩ := checked
  cases f with
  | roundTrip u =>
    simp only [Local.checkExtra,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at rest
    have pos : 0 < w.length := by cases w with
      | nil => simp [Local.valid,Local.firstName] at vw
      | cons => simp
    exact .inl ⟨valid_of_local vp,len,w,_,_,Local.replay_path rest.1.2,
      Local.replay_path back,visible (valid_of_local vw) pos rest.2⟩
  | oneWay _ =>
    simp only [test,Bool.and_eq_true,List.any_eq_true] at extra
    obtain ⟨ir,_,_,_,_,_,_,_,act⟩ := extra
    exact .inr ⟨w,_,⟨valid_of_local vw,distinct vw,irred ir⟩,activeAt_ok act,
      Local.replay_path back,cap⟩

theorem from_five (v : Proper s) (hi : 6 ≤ mu s) (pr : Projects s t)
    (h : Bare (state p) t) (x : Forward p) :
    ∃ z, Proper z ∧ seven z ∧ Cost ((fiveCost+12)*s.1.length) z s := by
  obtain ⟨q,_,vq,act,path,cap⟩ := x
  obtain ⟨_,_,run,len,eq⟩ := realize path vq.1 (Equivalent.refl _)
  exact incoming v hi pr run vq (Equivalent.trans (Equivalent.symm eq) h) act
    (Nat.le_trans (Nat.le_of_eq len) cap)

theorem to_visible (v : Proper s) (pr : Projects s t)
    (h : Bare (state p) t) (x : Loop p) :
    ∃ z, Proper z ∧ VisibleP z ∧ Cost (SmallSize.bound 7) s z ∧ Cost (SmallSize.bound 7) z s := by
  obtain ⟨vp,len,q,k,d,f,g,vis⟩ := x
  obtain ⟨_,_,out,_,eq⟩ := realize f vp h
  have vq := Bare.valid (Equivalent.symm eq) (out.valid (h.valid vp))
  obtain ⟨_,_,back,_,eq'⟩ := realize g vq eq
  have small : t.1.length ≤ 7 := by
    have n := Equivalent.length h
    rw [blank_state,Finite.size] at n
    simpa [blank] using Nat.le_trans (Nat.le_of_eq n.symm) len
  exact small_loop_visible v pr small out back (Equivalent.trans (Equivalent.symm h) eq') (vis.bare eq)

/-- The two clauses of Definition 31. The starting and intermediate
normalized rows may both be reducible. -/
theorem cases31 (pass : Local.Passes p) : Loop p ∨ IncomingFive p := by
  obtain ⟨vp,len,w,vw,_,⟨d,cap,back⟩,opts⟩ := pass
  have pos : 0 < w.length := by
    cases w with
    | nil => simp [Local.valid,Local.firstName] at vw
    | cons => simp
  rcases opts with ⟨⟨k,_,out⟩,l,pr⟩|⟨l,r,u,pr,five⟩
  · exact .inl ⟨valid_of_local vp,len,w,k,d,out,back,visible (valid_of_local vw) pos pr⟩
  · obtain ⟨vr,act⟩ := fivePattern five
    exact .inr ⟨w,_,vw,⟨d,cap,back⟩,vr,act,selected (valid_of_local vw) pos pr⟩

theorem definition31 (le : a ≤ b) (enough : radius ≤ a) (v : Proper s)
    (hi : 6 ≤ mu s) (pr : Projects s t) (h : Bare (state p) t) (req : Local.Passes p) :
    (geometry a b le).X s ∨ (geometry a b le).Y s := by
  rcases cases31 req with e|e
  · obtain ⟨z,vz,f,g,r⟩ := to_visible v pr h e
    have m : SmallSize.bound 7 ≤ a * s.1.length := by
      exact Nat.le_trans (by unfold radius at enough; omega) (Nat.le_mul_of_pos_right _ (positive v))
    exact .inl ⟨z,vz,f.four vz.1 vz.2.1,g.mono m,r.mono m⟩
  · obtain ⟨r,vr,act,cost⟩ := through_five v pr h e
    have high := Marked.high (Linked.edge vr v cost).symm hi
    obtain ⟨z,vz,sz,_,back⟩ := cycle_round vr high act
    refine .inr ⟨_,vz,sz,(back.cost.trans cost).mono ?_⟩
    change _ ≤ a * s.1.length
    rw [length cost]
    have k : fiveCost + 12 ≤ a := by unfold radius at enough; omega
    apply Nat.le_trans _ (Nat.mul_le_mul_right _ k)
    rw [Nat.add_mul]
    exact Nat.add_le_add_left (Nat.le_mul_of_pos_right _ (positive v)) _

theorem local_test (le : a ≤ b) (enough : radius ≤ a) (v : Proper s)
    (hi : 6 ≤ mu s) (pr : Projects s t) (h : Bare (state p) t) (req : p ∈ Local.required) :
    (geometry a b le).X s ∨ (geometry a b le).Y s :=
  definition31 le enough v hi pr h (Local.allPass p req)

theorem outside {root : State} (le : a ≤ b) (enough : radius ≤ a)
    (hi : 6 ≤ mu root) (ex : (geometry a b le).Exterior root s)
    (pr : Projects s t) (h : Bare (state p) t) : p ∉ Local.required := by
  intro req
  exact (local_test le enough ex.1.1 (Marked.high ex.1.2.2 hi) pr h req).elim
    ex.2.2.1 ex.2.2.2

end Qwe.Rauzy.Near
