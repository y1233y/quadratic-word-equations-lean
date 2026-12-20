import Qwe.ReturnIdentify
import Qwe.SelectValues

/-! A witness to condition A. If the negative names after the final
R win are an initial segment of its winning row, use +1 there and
−1 elsewhere, reversing these values at the old losing head. -/
namespace Qwe.Rauzy.Return
open Select
variable {s t : State} {a : Act} {d : Bool}

private theorem charges (p : Proper s) (e f : Nat → Int)
    (top : ∀ i, Mem s i → pos s d i = 0 → e i = 1)
    (bot : ∀ i, Mem s i → pos s (!d) i = 0 → f i = 1)
    (bound : ∀ i, Mem s i → (-1 ≤ e i ∧ e i ≤ 1) ∧ (-1 ≤ f i ∧ f i ≤ 1))
    (sign : ∀ i, Mem s i → (Neg s i → f i = -e i) ∧ (¬Neg s i → f i = e i))
    (u : ∀ i, Mem s i → ∀ j, Mem s j → pos s d i < pos s d j → e i ≥ e j)
    (v : ∀ i, Mem s i → ∀ j, Mem s j → pos s (!d) i < pos s (!d) j → f i ≥ f j) :
    conditionA s := by
  have mem := sub_kept p (l := names s.1) fun _ h => h
  cases d
  · exact condition p (a := e) (b := f) ⟨top _ (x_mem p) (u_zero p),bot _ (y_mem p) (v_zero p),
      fun i h => (bound i (mem _ h)).1,fun i h => sign i (mem _ h),
      fun i h j k => u i (mem _ h) j (mem _ k),fun i h j k => v i (mem _ h) j (mem _ k)⟩
  · refine condition p (a := f) (b := e) ⟨bot _ (x_mem p) (u_zero p),top _ (y_mem p) (v_zero p),
      fun i h => (bound i (mem _ h)).2,?_,
      fun i h j k => v i (mem _ h) j (mem _ k),fun i h j k => u i (mem _ h) j (mem _ k)⟩
    intro i hi
    have info := sign i (mem _ hi)
    exact ⟨fun z => by rw [info.1 z]; omega,fun z => (info.2 z).symm⟩

/-- A negative variable appears after a positive variable. -/
def Late (s : State) (d : Bool) (j : Nat) : Prop :=
  Mem s j ∧ Neg s j ∧ ∃ i, Mem s i ∧ Positive s i ∧ pos s d i < pos s d j

theorem condition_of_initial (p : Proper s) (m : Move s a t) (l : Layout s a.2 t d)
    (r : a.2.isR = true) (good : ∀ j, Mem t j → Neg t j → ∀ i, Mem t i → Positive t i → pos t d j < pos t d i) : conditionA s := by
  let e := fun i => if Negative.negative (forget t) i then (1 : Int) else -1
  let f := fun i => if i = a.2.loser then (1 : Int) else -1
  have h := (Bool.and_eq_true _ _).mp r
  have flags' := flags m p.1
  have mx := l.winner p.1
  have my := l.loser p.1
  apply charges (d := d) p e f
  · intro i mi z
    have eq : i = a.2.winner :=
      Classical.byContradiction fun ne =>
        different p.1 d mi mx ne (z.trans ((l.wins _).trans l.win_head).symm)
    simp [e,eq,flags'.2.1,h.1]
  · intro i mi z
    have eq : i = a.2.loser :=
      Classical.byContradiction fun ne => different p.1 _ mi my ne (z.trans l.lose_head.symm)
    simp [f,eq]
  · intro i _
    unfold e f
    split <;> split <;> omega
  · intro i _
    by_cases hi : i = a.2.loser
    · simp [hi,e,f,Select.Neg,flags'.2.2.1,h.2,(m.forget p.1).turns_positive r]
    · simp [e,f,hi,(m.forget p.1).untouched hi,Select.Neg]
  · intro i mi j mj lt
    rw [l.wins,l.wins] at lt
    cases hi : Negative.negative (forget t) i <;>
      cases hj : Negative.negative (forget t) j <;> simp [e,hi,hj]
    exact False.elim (Nat.lt_asymm lt (good _ ((mem_step m).mp mj) hj _ ((mem_step m).mp mi) hi))
  · intro i _ j _ lt
    have ne : j ≠ a.2.loser := by
      intro eq
      rw [eq,l.lose_head] at lt
      omega
    simp only [f,ite_eq_right ne]
    split <;> omega

theorem condition_of_no_late (p : Proper s) (m : Move s a t) (l : Layout s a.2 t d)
    (r : a.2.isR = true) (good : ¬∃ j, Late t d j) : conditionA s := by
  apply condition_of_initial p m l r
  intro j mj nj i mi pi
  have ne : j ≠ i := by
    rintro rfl
    exact Bool.noConfusion (nj.symm.trans pi)
  have := different (m.valid p.1) d mj mi ne
  have : ¬pos t d i < pos t d j := fun lt => good ⟨j,mj,nj,i,mi,pi,lt⟩
  omega

/-- An obstruction to a single move. No history appears here. -/
structure Critical (s : State) (a : Act) (t : State) (d : Bool) : Prop where
  start : Proper s
  finish : Proper t
  step : Move s a t
  rows : Layout s a.2 t d
  lost : a.2.isR = true
  active : Active t a.2.loser
  order : ¬BadOrder t d

theorem entry_cases {P : State → Prop} (all : ∀ s, P s → Proper s)
    (meet : Encounter P) :
    ∃ s a t d, P s ∧ P t ∧ Move s a t ∧ a.2.negWin = true ∧
      ((HasPositiveHead t ∧ BadOrder t d ∧ Layout s a.2 t d) ∨
       Critical s a t d) := by
  obtain ⟨s,t,L,a,x,h,away,_,m,pt,neg,hx,ax⟩ := meet
  have ps := h.last
  have p := all s ps
  obtain ⟨d,l⟩ := layout m p.1
  refine ⟨s,a,t,d,ps,pt,m,neg,?_⟩
  by_cases bad : BadOrder t d
  · exact .inl ⟨ax.1,bad,l⟩
  obtain ⟨r,hy⟩ := entered l (fun s hs => (all s hs).1) h away m pt neg ⟨x,hx,ax⟩ bad
  exact .inr ⟨p,all _ pt,m,l,r,hy,bad⟩

theorem obstruction {P : State → Prop} (all : ∀ s, P s → Proper s)
    (fail : ∀ s, P s → ¬conditionA s) (meet : Encounter P) :
    ∃ s a t d, P s ∧ P t ∧ Move s a t ∧ a.2.negWin = true ∧
      ((HasPositiveHead t ∧ BadOrder t d ∧ Layout s a.2 t d) ∨
       (Critical s a t d ∧ ∃ j, Late t d j)) := by
  obtain ⟨s,a,t,d,ps,pt,m,neg,ways⟩ := entry_cases all meet
  refine ⟨s,a,t,d,ps,pt,m,neg,?_⟩
  rcases ways with bad|c
  · exact .inl bad
  exact .inr ⟨c,Classical.byContradiction fun none =>
    fail _ ps (condition_of_no_late c.start m c.rows c.lost none)⟩

end Qwe.Rauzy.Return
