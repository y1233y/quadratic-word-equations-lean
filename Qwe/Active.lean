import Qwe.ActiveDefs
import Qwe.PositivePath

/-!
# First component of the positive names

In an S move the positive winner remains at the head of its row.
Every nonempty common prefix of the positive orders must contain it.
In the opposite row the move permutes only the entries before the
winner. This proves invariance in both directions without choosing a
particular sequence of inverse rotations.
-/
namespace Qwe.Rauzy

variable {s t : State} {u v w : Row} {a : Act} {i : Nat}

private theorem positive_swap (s : State) : posName s.swap = posName s := by
  funext i
  simp only [posName,Negative.negative,forget,strip,Prod.fst_swap,Prod.snd_swap,bne_comm]

private theorem active_mirror (p : Active s i) : Active s.swap i := by
  obtain ⟨⟨x,h,yes⟩,core⟩ := p
  refine ⟨⟨x,h.symm,by rwa [positive_swap]⟩,?_⟩
  intro k pos common
  simp only [positiveOrder,positive_swap,Prod.fst_swap,Prod.snd_swap] at common ⊢
  exact common.mem_iff.mpr (core k pos common.symm)

theorem headMember {j : Nat}
    (head : (names s.1).head? = some j ∨ (names s.2).head? = some j)
    (pos : posName s j = true) : Active s j := by
  refine ⟨⟨j,head,pos⟩,?_⟩
  rintro (_ | k) hk eq
  · contradiction
  have hit (r : Row) (first : (names r).head? = some j) :
      j ∈ (positiveOrder s r).take (k+1) := by
    obtain ⟨t,ht⟩ := List.head?_eq_some_iff.mp first
    rw [positiveOrder,ht,List.filter_cons_of_pos pos,List.take_succ_cons]
    exact List.mem_cons_self
  rcases head with l | r
  · exact hit _ l
  · exact eq.mem_iff.mpr (hit _ r)

theorem Move.active_head (m : Move s a t) (_v : Valid s)
    (hi : i = a.2.winner ∨ i = a.2.loser)
    (pos : Negative.negative (Rauzy.forget s) i = false) : Active s i := by
  refine headMember ?_ (by simp [posName,pos])
  rw [m.2] at hi
  rcases a with ⟨b,e⟩
  have turn : Turn s b t := m.1
  cases turn with
  | top h _ => cases h <;> simpa [event,Negative.event,names,eq_comm] using hi
  | bottom h _ => cases h <;> simpa [event,Negative.event,names,eq_comm] using hi.symm

namespace Active

private theorem off {x : Nat} (m : x ∉ names u) : signAt u x = false := by
  induction u with
  | nil => rfl
  | cons c u ih =>
    simp only [names,List.map_cons,List.mem_cons,not_or] at m
    rw [signAt_cons,ite_eq_right m.1,ih m.2]

private theorem sign_perm (p : v.Perm w) (nd : (names v).Nodup) :
    signAt w = signAt v := by
  funext x
  by_cases h : x ∈ names v
  · obtain ⟨c,m,rfl⟩ := List.mem_map.mp h
    exact (signAt_mem ((p.map Cell.name).nodup nd) (p.mem_iff.mp m)).trans
      (signAt_mem nd m).symm
  · exact (off (fun m => h ((p.map Cell.name).mem_iff.mpr m))).trans (off h).symm

private theorem rotate {x k : Nat} {p q r t : List Nat}
    (perm : p.Perm q) (miss : x ∉ p) (pos : 0 < k) :
    ((x::t).take k).Perm ((p ++ x::r).take k) ↔
    ((x::t).take k).Perm ((q ++ x::r).take k) := by
  have within {a b : List Nat} (h : a.Perm b) (no : x ∉ a)
      (common : ((x::t).take k).Perm ((a ++ x::r).take k)) :
      ((x::t).take k).Perm ((b ++ x::r).take k) := by
    have large : a.length ≤ k := by
      apply Nat.le_of_not_gt
      intro lt
      have hx := common.mem_iff.mp
        (show x ∈ (x::t).take k by cases k with
          | zero => contradiction
          | succ k => exact List.mem_cons_self)
      rw [List.take_append_of_le_length (Nat.le_of_lt lt)] at hx
      exact no (List.take_subset _ _ hx)
    apply common.trans
    rw [List.take_append,List.take_append,List.take_of_length_le large,
      List.take_of_length_le (show b.length ≤ k by rwa [← h.length_eq]),h.length_eq]
    exact h.append_right _
  exact ⟨within perm miss,within perm.symm (fun m => miss (perm.mem_iff.mpr m))⟩

private theorem fixed_order (m : Plus.Spin u v w) (nd : (names v).Nodup)
    (p : Nat → Bool) (head : ∃ c r, u = c::r ∧ p c.name = true)
    (k : Nat) (pos : 0 < k) :
    (((names u).filter p).take k).Perm (((names v).filter p).take k) ↔
      (((names u).filter p).take k).Perm (((names w).filter p).take k) := by
  cases m with
  | @take x y z t a r diff same sign =>
    obtain ⟨c,_,eq,px⟩ := head
    have hx := (List.cons.inj eq).1
    subst c
    let left := y.name :: names a
    let right := names a ++ [y.name]
    have perm : left.Perm right := by
      simpa [left,right] using (List.perm_middle (a := y.name) (l₁ := names a) (l₂ := [])).symm
    have orig : names (y::(a ++ z::r)) = left ++ x.name :: names r := by simp [names,left,same]
    have dest : names (a ++ y::z::r) = right ++ x.name :: names r := by simp [names,right,same]
    rw [orig] at nd
    have outside : x.name ∉ left := fun h =>
      (List.nodup_append.mp nd).2.2 _ h _ List.mem_cons_self rfl
    rw [orig,dest,List.filter_append,List.filter_append,
      show names (x::t) = x.name :: names t from rfl,
      List.filter_cons_of_pos px,List.filter_cons_of_pos px]
    exact rotate (perm.filter p) (fun m => outside (List.mem_filter.mp m).1) pos

end Active

theorem Plus.Spin.first_component (m : Plus.Spin u v w) (ok : Valid (u,v)) (i : Nat) :
    Active (u,w) i ↔ Active (u,v) i := by
  have nd : (names v).Nodup := ok.2.nodup ok.1
  have sign := Active.sign_perm m.perm nd
  have same : posName (u,w) = posName (u,v) := by
    funext j; simp [posName,Negative.negative,forget,strip,sign]
  have ready : Plus.Ready (posName (u,v)) u := by
    have h := m.ready (Plus.palette ok)
    simpa [Plus.Ready,posName,Negative.negative,forget,strip] using h
  obtain ⟨x,z,hx,px⟩ := ready
  have old : HasPositiveHead (u,v) := ⟨x.name,.inl (by simp [names,hx]),px⟩
  have new : HasPositiveHead (u,w) := ⟨x.name,.inl (by simp [names,hx]),by rwa [same]⟩
  simp only [Active,old,new,true_and,positiveOrder,same]
  constructor
  · intro h k hk eq
    exact h k hk ((Active.fixed_order m nd _ ⟨x,z,hx,px⟩ k hk).mp eq)
  · intro h k hk eq
    exact h k hk ((Active.fixed_order m nd _ ⟨x,z,hx,px⟩ k hk).mpr eq)

theorem Move.active (m : Move s a t) (v : Valid s) (h : a.2.negWin = false) (i : Nat) :
    Active t i ↔ Active s i := by
  rw [m.2] at h
  rcases a with ⟨b,j⟩
  have turn : Turn s b t := m.1
  cases turn with
  | top win _ =>
    exact (Plus.of_win win (v.2.nodup v.1) h).first_component v i
  | bottom win _ =>
    have p := (Plus.of_win win v.1 h).first_component ⟨v.2.nodup v.1,v.2.symm⟩ i
    exact ⟨fun a => active_mirror (p.mp (active_mirror a)),
      fun a => active_mirror (p.mpr (active_mirror a))⟩

theorem Path.active {as : List Act} (p : Path s as t) (v : Valid s) (h : OnlyS as)
    (i : Nat) : Active t i ↔ Active s i := by
  induction p with
  | nil => exact Iff.rfl
  | cons m _ ih =>
    have tail := ih (m.valid v) (fun j mem => h j (List.mem_cons_of_mem _ mem))
    exact tail.trans (m.active v (h _ List.mem_cons_self) i)

theorem Active.positive (h : Active s i) (v : Valid s) :
    i ∈ names s.1 ∧ Negative.negative (forget s) i = false := by
  have perm : (positiveOrder s s.1).Perm (positiveOrder s s.2) := v.2.filter _
  let k := (positiveOrder s s.1).length + 1
  have large : (positiveOrder s s.1).length ≤ k := Nat.le_succ _
  have other : (positiveOrder s s.2).length ≤ k := by rwa [← perm.length_eq]
  have mem := h.2 k (Nat.succ_pos _) (by
    rw [List.take_of_length_le large,List.take_of_length_le other]
    exact perm)
  obtain ⟨mi,yes⟩ := List.mem_filter.mp (List.take_subset _ _ mem)
  exact ⟨mi,by simpa [posName] using yes⟩

end Qwe.Rauzy
