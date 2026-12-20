import Qwe.PaperOrderIso
import Qwe.PaperReturnContract
import Qwe.PaperDiagramCount
import Qwe.OrderedLift

/-! §11.3. After the parallel neighbours have been contracted, read
each nonempty template cell once in each row. Their orders give the
point isomorphism, with the two colours exchanged if necessary. -/
namespace Qwe.Rauzy.Return.Paper.Groups
open Select Marked Promote
variable {s t : State} {f : Nat → Nat} {d : Bool}

theorem single_cycles (h : Groups s t d f) (inj : Injective s f) (v : Proper s) (w : Proper t) :
    cycles s = cycles (restricted s t f) ∧ s.1.length = (restricted s t f).1.length := by
  let a := if d then s.swap else s
  let z := restricted s t f
  have va : Proper a := by cases d; exact v; exact Near.flip v
  have vz : Proper z := h.compact v w
  have same : cycles a = cycles s := by cases d; rfl; exact Seven.swap_cycles v (Near.flip v)
  have mt (i) : Mem a i ↔ Mem s i := by cases d; exact Iff.rfl; exact v.1.2.mem_iff.symm
  have m (i) : i ∈ names z.1 ↔ ∃ x ∈ names a.1, f x = i := by
    change Mem z i ↔ ∃ x, Mem a x ∧ f x = i
    simp only [mt,h.kept_iff v,z]
  have upper (i) : U a i = pos s d i := by cases d <;> rfl
  have lower (i) : V a i = pos s (!d) i := by cases d <;> rfl
  have top : names z.1 = (names a.1).map f := by
    apply ordered_map va.1.1 vz.1.1 m
    intro i hi j hj lt
    have x := (mt i).mp hi
    have y := (mt j).mp hj
    have diff : f i ≠ f j := fun e => by have := inj x y e; subst j; omega
    change U a i < U a j at lt
    rw [upper,upper] at lt
    exact (cut_u (h.hit v x) (h.hit v y)).mpr ((h.order x y diff).1.mp lt)
  have bot : names z.2 = (names a.2).map f := by
    apply ordered_map (va.1.2.nodup va.1.1) (vz.1.2.nodup vz.1.1)
    · intro i
      rw [←vz.1.2.mem_iff,m]
      simp only [va.1.2.mem_iff]
    intro i hi j hj lt
    have x := (mt i).mp (va.1.2.mem_iff.mpr hi)
    have y := (mt j).mp (va.1.2.mem_iff.mpr hj)
    have diff : f i ≠ f j := fun e => by have := inj x y e; subst j; omega
    change V a i < V a j at lt
    rw [lower,lower] at lt
    exact (cut_v w (h.hit v x) (h.hit v y)).mpr ((h.order x y diff).2.mp lt)
  have rel : Bare a z := by
    apply same_rows va vz top bot
    intro i hi
    have x := (mt i).mp hi
    have neg : Select.Neg a i ↔ Select.Neg s i := by cases d; exact Iff.rfl; exact by simp [a,Select.Neg,Near.swap_sign]
    exact (cut_neg w (h.hit v x)).trans ((show Select.Neg t (f i) ↔ Select.Neg s i by
      rw [Select.Neg,Select.Neg,h.signs x]).trans neg.symm)
  have size : s.1.length = a.1.length := by
    cases d
    · rfl
    · simpa [names,a] using v.1.2.length_eq
  exact ⟨same.symm.trans (Seven.bare_cycles va vz rel),size.trans (by
    simpa [names] using (congrArg List.length top).symm)⟩
end Qwe.Rauzy.Return.Paper.Groups
