import Qwe.NearFast

/-! §§13.5–14.1. Gather the lists at A, transfer them in target order
to D, send them back to A in that order, then reverse the target's
gathering steps. A transfer at A→D may also correct an orientation.
For Lemma 36 this correction is the identity. -/
namespace Qwe.Rauzy.Markers.PaperLists

variable {A B C : Lists} {ns : List Nat} {E : Graph} {i j : Nat}
    {x y : Token} {u w z : Word}

structure Star (E : Graph) (ns : List Nat) (i j : Nat) : Prop where
  center : i ∈ ns
  buffer : j ∈ ns
  diff : i ≠ j
  out : ∀ k ∈ ns, i ≠ k → E i false k false
  back : ∀ k ∈ ns, i ≠ k → E k false i false

def pile (i : Nat) (w : Word) : Lists := setL (fun _ => []) i w

private theorem flat_take (nd : ns.Nodup) (hi : i ∈ ns) (B : Lists) :
    (ns.flatMap (setL B i (x :: B i))).Perm (x :: ns.flatMap B) := by
  obtain ⟨l,r,eq⟩ := List.mem_iff_append.mp hi
  have p : ns.Perm (i::(l ++ r)) := eq.symm ▸ List.perm_middle
  have fresh := (List.nodup_cons.mp (p.nodup nd)).1
  apply (p.flatMap_right _).trans
  rw [List.flatMap_cons,setL_same,flat_set _ fresh,List.cons_append]
  exact (p.symm.flatMap_right B).cons x

private theorem flat_pile (nd : ns.Nodup) (hi : i ∈ ns) :
    (ns.flatMap (pile i w)).Perm w := by
  obtain ⟨l,r,eq⟩ := List.mem_iff_append.mp hi
  have p : ns.Perm (i::(l ++ r)) := eq.symm ▸ List.perm_middle
  have fresh := (List.nodup_cons.mp (p.nodup nd)).1
  apply (p.flatMap_right _).trans
  rw [List.flatMap_cons,pile,setL_same,flat_set _ fresh]
  rw [List.flatMap_eq_nil_iff.mpr (by simp),List.append_nil]

private theorem both (h : E i false j false)
    (x : Token) (B : Lists) :
    Shift E (setL B i (x :: B i)) (setL B j (x :: B j)) := by
  cases x
  exact .one h rfl (at_end false _ _)

/-- When using the standard numbering of §14, take B (name 2) first,
then C (name 3), before processing any of the other lists. For §13.5
this tie breaking is immaterial. -/
private theorem choose_list (more : ∃ k, i ≠ k ∧ ∃ x v, B k = x :: v) :
    ∃ k, i ≠ k ∧ (∃ x v, B k = x :: v) ∧
      ((i ≠ 2 ∧ B 2 ≠ []) → k = 2) ∧
      ((i ≠ 3 ∧ B 3 ≠ []) → k = 2 ∨ k = 3) := by
  by_cases b : i ≠ 2 ∧ B 2 ≠ []
  · exact ⟨2,b.1,List.exists_cons_of_ne_nil b.2,fun _ => rfl,fun _ => .inl rfl⟩
  by_cases c : i ≠ 3 ∧ B 3 ≠ []
  · exact ⟨3,c.1,List.exists_cons_of_ne_nil c.2,fun h => False.elim (b h), fun _ => .inr rfl⟩
  obtain ⟨k,n,e⟩ := more
  exact ⟨k,n,e,fun h => False.elim (b h),fun h => False.elim (c h)⟩

/-- Move the first marker of a noncentral list to the front of A.
This is reversible and leaves the old list of A as a suffix. -/
theorem gather {B : Lists} (star : Star E ns i j) (nd : ns.Nodup) (dom : domain ns B) :
    ∃ w, (ns.flatMap B).Perm w ∧
      Plan E (mass ns B - (B i).length) B (pile i w) ∧
      Plan E (mass ns B - (B i).length) (pile i w) B := by
  by_cases more : ∃ k, i ≠ k ∧ ∃ x v, B k = x :: v
  · obtain ⟨k,ne,⟨x,v,hk⟩,_⟩ := choose_list more
    have mk := support dom (show x ∈ B k by simp [hk])
    let base := setL B k v
    let next := setL base i (x :: base i)
    have old : setL base k (x :: base k) = B := by
      simp only [base,setL_same,setL_over,←hk,setL_old]
    have forth : Shift E B next := old ▸ both (star.back _ mk ne) x base
    have back : Shift E next B := old ▸ both (star.out _ mk ne) x base
    have perm : (ns.flatMap B).Perm (ns.flatMap next) := by
      have p := (flat_take (x := x) nd mk base).trans (flat_take nd star.center base).symm
      rw [old] at p
      exact p
    have len : mass ns B = mass ns next := perm.length_eq
    have add : (next i).length = (B i).length + 1 := by
      simp [next,base,ne]
    have room := row_bound (A := next) star.center
    have cost : mass ns B - (B i).length = (mass ns next - (next i).length) + 1 := by omega
    obtain ⟨z,p,q,r⟩ := gather star nd ((dom.set mk).set star.center)
      (B := next)
    rw [cost]
    exact ⟨z,perm.trans p,.step forth q,r.trans (.step back .idle)⟩
  have done : B = pile i (B i) := by
    funext k
    by_cases same : k = i
    · simp [pile,same]
    rw [pile,setL_other same]
    cases e : B k with
    | nil => rfl
    | cons a l => exact False.elim (more ⟨k,Ne.symm same,a,l,e⟩)
  refine ⟨B i,?_,?_,?_⟩
  · exact (congrArg (List.flatMap · ns) done) ▸ (flat_pile nd star.center)
  · rw [←done]; exact .idle
  · rw [←done]; exact .idle
termination_by mass ns B - (B i).length
decreasing_by exact Nat.lt_of_succ_le (Nat.le_of_eq cost.symm)

def Allow (E : Graph) (i j : Nat) (f : Token → Token) : Prop :=
  ∀ x : Token, ∀ B : Lists, ∀ z, Slot (B j) (f x) z →
    Shift E (setL B i (x :: B i)) (setL B j z)

theorem unchanged (h : E i false j false) : Allow E i j id := by
  rintro ⟨x,b⟩ B z slot
  exact .one h rfl slot

/-- Only two lists are nonempty in the middle phase. -/
private def pair (i j : Nat) (u w : Word) := setL (pile i u) j w

private theorem pair_move {f : Token → Token} (a : Allow E i j f) (ne : i ≠ j)
    (slot : Slot w (f x) z) :
    Shift E (pair i j (x::u) w) (pair i j u z) := by
  let B := pair i j u w
  have right : B j = w := setL_same ..
  have left : B i = u := by simp [B,pair,pile,ne]
  have h := a x B z (right.symm ▸ slot)
  have src : setL B i (x :: B i) = pair i j (x::u) w := by
    rw [left]
    funext k
    by_cases ki : k = i
    · simp [ki,ne,pair,pile]
    by_cases kj : k = j
    · simp [B,kj,Ne.symm ne,pair]
    · simp [B,ki,kj,pair,pile]
  rw [src,show setL B j z = pair i j u z from setL_over ..] at h
  exact h

private theorem empty_end (ne : i ≠ j) : pair i j u [] = pile i u := by
  have hz : pile i u j = [] := setL_other (Ne.symm ne) _ _
  exact (congrArg (setL (pile i u) j) hz.symm).trans (setL_old ..)

private theorem empty_start (i j : Nat) (w : Word) : pair i j [] w = pile j w := by
  have zz : pile i [] = fun _ => [] := setL_old (fun _ => []) _
  rw [pair,zz]; rfl

/-- Insert each arriving marker into D in its target relative order. -/
private theorem sort_to_buffer {f : Token → Token} (ne : i ≠ j)
    (can : Allow E i j f) (goal : z.Nodup)
    (order : w.Sublist z) (same : (u.map f ++ w).Perm z) :
    Plan E u.length (pair i j u w) (pile j z) := by
  induction u generalizing w with
  | nil =>
    have e := order.eq_of_length same.length_eq
    rw [empty_start,e]
    exact .idle
  | cons x u ih =>
    have p : (f x :: (u.map f ++ w)).Perm z := same
    have hit := p.mem_iff.mp List.mem_cons_self
    have outside : f x ∉ w := fun h =>
      (List.nodup_cons.mp (p.symm.nodup goal)).1 (List.mem_append_right _ h)
    obtain ⟨b,slot,sub⟩ := place order hit outside
    have next := ((slot.perm.append_left (u.map f)).trans List.perm_middle).trans p
    exact .step (pair_move can ne slot) (ih sub next)

/-- Return D to A, placing each new marker at the end. -/
private theorem return_in_order (ne : i ≠ j) (h : E i false j false) (u w : Word) :
    Plan E u.length (pair i j u w) (pile j (w ++ u)) := by
  induction u generalizing w with
  | nil => rw [empty_start,List.append_nil]; exact .idle
  | cons x u ih =>
    have sl : Slot w (id x) (w ++ [x]) := at_end true _ _
    exact .step (pair_move (unchanged h) ne sl) (by simpa using ih (w ++ [x]))

theorem sort (star : Star E ns i j) {f : Token → Token} (can : Allow E i j f)
    (goal : z.Nodup) (same : (u.map f).Perm z) :
    Plan E (u.length + z.length) (pile i u) (pile i z) := by
  have toD := sort_to_buffer (w := []) star.diff can goal (List.nil_sublist z) (by simpa)
  have fromD := return_in_order (Ne.symm star.diff) (star.back _ star.buffer star.diff) z []
  rw [empty_end star.diff] at toD
  rw [empty_end (Ne.symm star.diff),List.nil_append] at fromD
  exact toD.trans fromD

theorem linear (star : Star E ns i j) {f : Token → Token} (can : Allow E i j f)
    (nd : ns.Nodup) (x : domain ns A) (y : Clean ns B)
    (same : ((ns.flatMap A).map f).Perm (ns.flatMap B)) :
    Plan E (mass ns A * 4) A B := by
  obtain ⟨u,p,go,_⟩ := gather star nd x
  obtain ⟨z,q,_,back⟩ := gather star nd y.1
  have nd' : (ns.flatMap B).Nodup :=
    List.Pairwise.of_map Prod.fst (fun _ _ n e => n (congrArg Prod.fst e)) y.2
  have perm := ((p.symm.map f).trans same).trans q
  have mid := sort star can (q.nodup nd') perm
  have l : mass ns A = u.length := p.length_eq
  have r : mass ns B = z.length := q.length_eq
  have eq := perm.length_eq
  rw [List.length_map] at eq
  exact ((go.trans mid).trans back).mono (by omega)


/-- The two negative lists are emptied first in §14.1. On each
A→D transfer select the final orientation of that marker. -/
theorem oriented (hub : Hub E ns) (nd : ns.Nodup)
    (x : Clean ns A) (y : Clean ns B) (same : (ids ns A).Perm (ids ns B)) :
    Plan E (mass ns A * 4) A B := by
  let target := ns.flatMap B
  let orient := fun n : Nat => (n,(target.lookup n).getD false)
  let fix := orient ∘ Prod.fst (β := Bool)
  have eq : (ids ns B).map orient = target := by
    unfold ids
    rw [List.map_map]
    change target.map _ = _
    refine (List.map_congr_left (g := id) (l := target) ?_).trans (List.map_id _)
    rintro ⟨k,b⟩ hit
    have get : target.lookup k = some b := by
      obtain ⟨u,v,e⟩ := List.mem_iff_append.mp hit
      refine List.lookup_eq_some_iff.mpr ⟨u,v,e,?_⟩
      intro t ht
      have uniq : (target.map Prod.fst).Nodup := y.2
      rw [e,List.map_append,List.nodup_append] at uniq
      exact bne_iff_ne.mpr (Ne.symm (uniq.2.2 _ (List.mem_map_of_mem ht) _ List.mem_cons_self))
    simp [orient,get]
  have perm : ((ns.flatMap A).map fix).Perm target := by
    have e := same.map orient
    rw [eq,ids,List.map_map] at e
    exact e
  have star : Star E ns 0 4 := ⟨hub.first,hub.last,by decide,hub.out,hub.back⟩
  have change : Allow E 0 4 fix := by
    rintro ⟨k,b⟩ C z sl
    change Slot (C 4) (k,(target.lookup k).getD false) z at sl
    generalize (target.lookup k).getD false = c at sl
    cases b <;> cases c
    · exact .one (hub.out 4 hub.last (by decide)) rfl sl
    · exact .one hub.twist rfl sl
    · exact .one hub.twist rfl sl
    · exact .one (hub.out 4 hub.last (by decide)) rfl sl
  exact linear star change nd x.1 y perm

end Qwe.Rauzy.Markers.PaperLists
