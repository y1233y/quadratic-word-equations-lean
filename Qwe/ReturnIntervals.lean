import Qwe.ReturnStandard

/-! The inside predicate and the order of two negative names within
one positive gap survive the rotations used in standardization. -/
namespace Qwe.Rauzy.Return
open Select
variable {s t : State} {d b : Bool} {x i j k : Nat}

structure Mark (s : State) (i : Nat) : Prop where
  mem : Mem s i
  neg : Neg s i

theorem Mark.ne (a : Mark s i) (p : Proper s) (h : Active s j) : i ≠ j := by
  intro e
  subst i
  exact Bool.noConfusion (a.neg.symm.trans (h.positive p.1).2)

theorem Mark.diff (a : Mark s i) (p : Proper s) (h : Active s j) (d : Bool) :
    pos s d i ≠ pos s d j :=
  different p.1 d a.mem (h.positive p.1).1 (a.ne p h)

def Interval (s : State) (d : Bool) (i j : Nat) :=
  pos s d i < pos s d j ∧
    ∀ r, Active s r → (pos s d i < pos s d r ↔ pos s d j < pos s d r)

theorem Cut.mark (h : Cut s t b k x) (p : Proper s) : Mark s i ↔ Mark t i := by
  rw [show Mark s i = (Mem s i ∧ Neg s i) from propext ⟨fun e => ⟨e.mem,e.neg⟩,fun e => ⟨e.1,e.2⟩⟩,
    show Mark t i = (Mem t i ∧ Neg t i) from propext ⟨fun e => ⟨e.mem,e.neg⟩,fun e => ⟨e.1,e.2⟩⟩,
    h.mem,h.negative p]

private theorem rotating {a z p q r : Nat}
    (ha : a < z) (lt : p < q)
    (f : Nat → Nat) (eq : ∀ n, f n = if n < a then n + (z-a)
      else if n < z then n-a else n)
    (h : p < a ↔ q < a) (u : p < z ↔ q < z) (v : p < r ↔ q < r) :
    f p < f q ∧ (f p < f r ↔ f q < f r) := by
  rw [eq p,eq q,eq r]
  split <;> (repeat' first | omega | split)

theorem Cut.interval (h : Cut s t b k x) (p : Proper s) (z : Interval s d i j) :
    Interval t d i j := by
  rcases nondist b d with rfl|rfl
  · let f := fun n => if n < pos s d k then n + (pos s d x - pos s d k)
      else if n < pos s d x then n - pos s d k else n
    have next (r) (hr : Active s r) : pos t d i < pos t d j ∧
        (pos t d i < pos t d r ↔ pos t d j < pos t d r) := by
      rw [h.formula,h.formula,h.formula]
      exact rotating h.low z.1 f (fun _ => rfl) (z.2 k h.hk) (z.2 x h.hx) (z.2 r hr)
    exact ⟨(next k h.hk).1,fun r hr => (next r ((h.active p).mpr hr)).2⟩
  · unfold Interval
    simp only [h.stable,←h.active p]
    exact z

/-- Cutting at a positive head cannot turn a separated pair into
an unseparated one. The first cut allows a negative string at the
beginning, provided i itself is at the beginning. -/
theorem Cut.reverse_interval (h : Cut s t d k x) (p : Proper s)
    (mi : Mark s i) (mj : Mark s j)
    (good : Active s (head s d) ∨ pos s d i = 0) (z : Interval t d i j) :
    Interval s d i j := by
  have hx := h.low
  have same := z.2 x ((h.active p).mp h.hx)
  rw [h.hit] at same
  have sep : pos s d i < pos s d k ↔ pos s d j < pos s d k := by
    have ht := z.1
    rw [h.formula,h.formula] at ht same
    rcases good with hd|zero
    · have split' := z.2 _ ((h.active p).mp hd)
      have nd := mi.diff p hd d
      have nd' := mj.diff p hd d
      rw [h.formula,h.formula,h.formula,head_zero] at split'
      rw [head_zero] at nd nd'
      by_cases hk : pos s d k = 0
      · omega
      simp only [ite_eq_left (by omega : 0 < pos s d k)] at split'
      split at ht <;> split at ht <;> (repeat' first | omega | split at ht | split at same | split at split')
    · have diff := mi.diff p h.hk d
      repeat' first | omega | split at ht | split at same
  have pre : pos s d i < pos s d x ↔ pos s d j < pos s d x := by
    rw [h.formula,h.formula] at same
    repeat' first | omega | split at same
  have lt := z.1
  rw [h.formula,h.formula] at lt
  refine ⟨by repeat' first | omega | split at lt,?_⟩
  intro r hr
  have e := z.2 r ((h.active p).mp hr)
  rw [h.formula,h.formula,h.formula] at e
  repeat' first | omega | split at e

theorem Chain.transfer {u : State} (c : Chain s u) (p : Proper s)
    (prop : State → Prop) (start : prop s)
    (next : ∀ {s t : State} {d : Bool} {k x : Nat}, Proper s → BothHeads s →
      Cut s t d k x → prop s → prop t) : prop u := by
  induction c with
  | stop => exact start
  | more _ both h _ ih => exact ih h.wt (next p both h start)

theorem Standardized.mark (h : Standardized s t d) (p : Proper s) (m : Mark s i) :
    Mark t i := by
  obtain ⟨_,_,_,a,r⟩ := h.steps
  exact r.transfer a.wt (fun t => Mark t i) ((a.mark p).mp m)
    (fun v _ c e => (c.mark v).mp e)

theorem Standardized.inner (h : Standardized s t d) (p : Proper s) (b : Bool) :
    Inner s b i ↔ Inner t b i := by
  obtain ⟨_,_,_,a,r⟩ := h.steps
  exact r.transfer a.wt (fun t => Inner s b i ↔ Inner t b i) (a.inner p b)
    (fun v _ c e => e.trans (c.inner v b))

theorem Standardized.interval (h : Standardized s t d) (p : Proper s) (hit : Interval s b i j) :
    Interval t b i j := by
  obtain ⟨_,_,_,a,r⟩ := h.steps
  exact r.transfer a.wt (fun t => Interval t b i j) (a.interval p hit)
    (fun v _ c e => c.interval v e)


theorem Cut.guard (h : Cut s t b k x) (p : Proper s)
    (mi : Mark s i) (mj : Mark s j)
    (good : b = d → Active s (head s b) ∨ pos s b i = 0)
    (no : ¬Interval s d i j) : ¬Interval t d i j := by
  intro z
  apply no
  rcases nondist b d with rfl|rfl
  · exact h.reverse_interval p mi mj (good rfl) z
  · unfold Interval at z
    simp only [h.stable,←h.active p] at z
    exact z

theorem Standardized.guard (h : Standardized s t d) (p : Proper s)
    (mi : Mark s i) (mj : Mark s j) (zero : pos s d i = 0) (no : ¬Interval s b i j) :
    ¬Interval t b i j := by
  obtain ⟨_,_,_,a,r⟩ := h.steps
  have final := r.transfer a.wt (fun t => Mark t i ∧ Mark t j ∧ ¬Interval t b i j)
    ⟨(a.mark p).mp mi,(a.mark p).mp mj,a.guard p mi mj (fun _ => .inr zero) no⟩
    (fun v both c e => ⟨(c.mark v).mp e.1,(c.mark v).mp e.2.1,
      c.guard v e.1 e.2.1 (fun _ => .inl (both _)) e.2.2⟩)
  exact final.2.2

theorem Standard.inside (std : Standard s) (m : Mark s i) (h : Inner s d i) :
    pos s d (head s d) < pos s d i ∧ pos s d i < pos s d (head s (!d)) := by
  obtain ⟨j,hj,lt⟩ := h
  have ne := m.diff std.ok (std.live d) d
  have zero := head_zero s d
  exact ⟨by omega,Nat.lt_of_lt_of_le lt (std.last d j hj)⟩

theorem Standard.outside (std : Standard s) (m : Mark s i) (h : ¬ Inner s d i) :
    pos s d (head s (!d)) < pos s d i := by
  have ne := m.diff std.ok (std.live (!d)) d
  have le : ¬pos s d i < pos s d (head s (!d)) :=
    fun lt => h ⟨_,std.live (!d),lt⟩
  omega

end Qwe.Rauzy.Return
