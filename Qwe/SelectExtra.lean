import Qwe.FiniteSelect
import Qwe.SelectExtraMap
import Qwe.SelectExtraCheck
import Qwe.SelectOrder

/-! §10.2, clauses 2–4. Keep the heads and the indicated names, then
read their position classes in the normalized finite pair. -/
namespace Qwe.Rauzy.Select

variable {s t : State} {l : List Nat} {f : Nat → Nat}

theorem Special.numbered_cut (h : Special s l) (v : Proper s) (c : Proper (cut s l))
    (num : Numbering (cut s l) t f) : Special t (l.map f) := by
  have mem {i} (hi : i ∈ kept s l) : Mem (cut s l) i :=
    (mem_cut ..).mpr ⟨sub_kept v h.included _ hi,hi⟩
  have nx : X t = f (X s) := by rw [num.x c,cut_x v]
  have ny : Y t = f (Y s) := by rw [num.y c,cut_y v]
  have mx : Mem (cut s l) (X s) := mem (by simp [kept])
  have my : Mem (cut s l) (Y s) := mem (by simp [kept])
  have left {i} (hi : i ∈ kept s l) : Left t (f i) ↔ Left s i := by
    rw [Left,ny,num.u,num.u,cut_u (mem hi) my]
    rfl
  have right {i} (hi : i ∈ kept s l) : Right t (f i) ↔ Right s i := by
    rw [Right,nx,num.v,num.v,cut_v v (mem hi) mx]
    rfl
  have other {i} (hi : i ∈ kept s l) (o : Other s i) : Other t (f i) := by
    rw [Other,nx,ny]
    exact ⟨num.mem (mem hi),fun eq => o.2.1 (num.inj _ _ eq),fun eq => o.2.2 (num.inj _ _ eq)⟩
  have arm {i} (hi : i ∈ kept s l) (a : Arm s i) : Arm t (f i) := by
    rw [Arm,left hi,right hi]
    exact ⟨other hi a.1,a.2⟩
  have out {i} (hi : i ∈ kept s l) (a : Outer s i) : Outer t (f i) := by
    rw [Outer,left hi,right hi]
    exact ⟨other hi a.1,a.2⟩
  have both {i} (hi : i ∈ kept s l) (a : Both s i) : Both t (f i) := by
    rw [Both,left hi,right hi]
    exact ⟨other hi a.1,a.2⟩
  have edge {i j} (hi : i ∈ kept s l) (hj : j ∈ kept s l) :
      Edge t (f i) (f j) ↔ Edge s i j := by
    rw [Edge,num.u,num.u,num.v,num.v,cut_u (mem hi) (mem hj),cut_v v (mem hi) (mem hj)]
    rfl
  have pre {i j} (hi : i ∈ kept s l) (hj : j ∈ kept s l) :
      Pre t (f i) (f j) ↔ Pre s i j := by
    rw [Pre,left hi,num.u,num.u,num.v,num.v,cut_u (mem hi) (mem hj),cut_v v (mem hi) (mem hj)]
    rfl
  have neg {i} (hi : i ∈ kept s l) : Neg t (f i) ↔ Neg s i :=
    (num.neg _ (mem hi)).trans (cut_neg v (mem hi))
  cases h with
  | @outerNeg w z a b e n =>
    have hw : w ∈ kept s [w,z] := by simp [kept]
    have hz : z ∈ kept s [w,z] := by simp [kept]
    exact .outerNeg (arm hw a) (out hz b) ((edge hw hz).mpr e) ((neg hz).mpr n)
  | @outerPair w z k a b d e g bad =>
    have hw : w ∈ kept s [w,z,k] := by simp [kept]
    have hz : z ∈ kept s [w,z,k] := by simp [kept]
    have hk : k ∈ kept s [w,z,k] := by simp [kept]
    exact .outerPair (arm hw a) (out hz b) (out hk d) ((edge hz hk).mpr e)
      ((edge hw hz).mpr g) (fun e => bad ((edge hw hk).mp e))
  | @same w z k a b d diff n n' bad =>
    have hw : w ∈ kept s [w,z,k] := by simp [kept]
    have hz : z ∈ kept s [w,z,k] := by simp [kept]
    have hk : k ∈ kept s [w,z,k] := by simp [kept]
    exact .same (arm hw a) (both hz b) (both hk d) (fun e => diff (num.inj _ _ e))
      ((neg hz).mpr n) ((neg hk).mpr n') (fun e => bad ((edge hz hk).mp e))
  | @positive w z a b n eq =>
    have hw : w ∈ kept s [w,z] := by simp [kept]
    have hz : z ∈ kept s [w,z] := by simp [kept]
    exact .positive (arm hw a) (both hz b) (fun e => n ((neg hz).mp e))
      ((neg hw).trans (eq.trans (pre hw hz).symm))

theorem special_extra (v : Proper s) (neg : BothNegative s) (h : Special s l)
    (ir : Irred (cut s l)) : Finite.Extra (cut s l) := by
  have c : Proper (cut s l) := ⟨cut_valid v l,cut_distinct v l,ir⟩
  obtain ⟨p,e,hp,_⟩ := Finite.input c (cut_both v neg l)
  have forward : Bare (cut s l) (Finite.state p) := Equivalent.symm e
  obtain ⟨f,num⟩ := Numbering.of_bare c.1 forward
  refine ⟨p,e,Normal.check (forward.valid c.1) (h.numbered_cut v c num) ?_⟩
  have len : p.length = (cut s l).1.length := by simpa [Local.indices] using hp.length_eq
  rw [len,List.length_map,cut_size v h.included (h.unique v)]

end Qwe.Rauzy.Select
