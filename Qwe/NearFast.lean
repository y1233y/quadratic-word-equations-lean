import Qwe.MarkerTrace
/-! Linear marker plans using a star and one reversible orientation
choice. At every stage a pending prefix precedes a settled subsequence.
Only the first token of a pending prefix ever needs to be exposed. -/
namespace Qwe.Rauzy.Markers

structure Hub (E : Graph) (ns : List Nat) : Prop where
  support : Supported E ns
  first : 0 ∈ ns
  last : 4 ∈ ns
  out : ∀ i ∈ ns, 0 ≠ i → E 0 false i false
  back : ∀ i ∈ ns, 0 ≠ i → E i false 0 false
  twist : E 0 false 4 true

variable {A B C : Lists} {ns : List Nat} {E : Graph} {i j x : Nat}
    {a b : Bool} {z : Word}

theorem Hub.send (h : Hub E ns) (hi : i ∈ ns) (hj : j ∈ ns) (B : Lists)
    (slot : Slot (B j) (x,b) z) (a : Bool) :
    Plan E 4 (setL B i ((x,a)::B i)) (setL B j z) := by
  have one : Plan E 1 (setL B i ((x,a)::B i)) (setL B 0 ((x,a)::B 0)) := by
    by_cases e : 0 = i
    · rw [e]; exact .idle
    exact .step (.one (h.back i hi e) rfl (at_end false _ _)) .idle
  have two : Shift E (setL B 0 ((x,a)::B 0)) (setL B 4 ((x,b)::B 4)) := by
    cases a <;> cases b
    · exact .one (h.out 4 h.last (by decide)) rfl (at_end false _ _)
    · exact .one h.twist rfl (at_end false _ _)
    · exact .one h.twist rfl (at_end false _ _)
    · exact .one (h.out 4 h.last (by decide)) rfl (at_end false _ _)
  apply one.trans (m := 3)
  apply Plan.step two
  by_cases e : 0 = j
  · subst j; exact .step (.one (h.back 4 h.last (by decide)) rfl slot) .idle
  exact .step (.one (h.back 4 h.last (by decide)) rfl (at_end false _ _))
    (.step (.one (h.out j hj e) rfl slot) .idle)

private theorem preserve {n : Nat} (p : Plan E n A B) (h : Hub E ns) (nd : ns.Nodup) :
    (ids ns A).Perm (ids ns B) := by
  induction p with
  | idle => exact .rfl
  | step m _ ih =>
    apply List.Perm.trans _ ih
    cases m with
    | one e _ sl =>
      obtain ⟨hi,hj,_⟩ := h.support e
      exact (pop_ids nd hi (at_end _ _ _)).trans (pop_ids nd hj sl).symm

private structure Settling (ns : List Nat) (A B C : Lists) : Prop where
  src : domain ns A
  settled : domain ns B
  target : domain ns C
  order : ∀ i, (B i).Sublist (C i)
  clean : (ids ns (join A B)).Nodup
  perm : (ids ns (join A B)).Perm (ids ns C)

private theorem advance (h : Settling ns A B C) (nd : ns.Nodup) (hub : Hub E ns)
    {y : Token} {w : Word} (head : A i = y :: w) :
    ∃ B', Settling ns (setL A i w) B' C ∧
      Plan E 4 (join A B) (join (setL A i w) B') := by
  have hi := support h.src (show y ∈ A i by simp [head])
  have hit := h.perm.mem_iff.mp (id_mem (A := join A B) hi
    (show y ∈ join A B i by simp [join,head]))
  obtain ⟨⟨x,b⟩,mem,eq⟩ := List.mem_map.mp hit
  change x = y.1 at eq
  subst x
  obtain ⟨j,hj,here⟩ := List.mem_flatMap.mp mem
  let R := setL A i w
  let base := join R B
  have st : join A B = setL base i (y :: (w ++ B i)) := by
    unfold base R
    rw [join_left,setL_over,show y :: (w ++ B i) = join A B i by simp [join,head],setL_old]
  have hs : Slot (base i) y (y :: (w ++ B i)) := by
    simp only [base,join,R,setL_same]
    exact ⟨[],_,rfl,rfl⟩
  have unique := h.clean
  rw [st] at unique
  have fresh := (List.nodup_cons.mp ((pop_ids nd hi hs).nodup unique)).1
  have miss : (y.1,b) ∉ B j :=
    fun m => fresh (id_mem (A := base) (x := (y.1,b)) hj (List.mem_append_right (R j) m))
  obtain ⟨z,sl,sub⟩ := place (h.order j) here miss
  have plan : Plan E 4 (join A B) (join R (setL B j z)) := by
    rw [st,join_right]
    have e := hub.send hi hj base (sl.extend (R j)) y.2
    simpa only [base,join,R,setL_same] using e
  have ord := preserve plan hub nd
  refine ⟨setL B j z,⟨h.src.set hi,h.settled.set hj,h.target,?_,ord.nodup h.clean,
    ord.symm.trans h.perm⟩,plan⟩
  intro a
  by_cases eq : a = j
  · subst a; rwa [setL_same]
  rw [setL_other eq]; exact h.order _

private theorem settle {A B : Lists} (h : Settling ns A B C) (nd : ns.Nodup) (hub : Hub E ns) :
    Plan E (mass ns A * 4) (join A B) C := by
  by_cases rem : ∃ i x w, A i = x :: w
  · obtain ⟨i,x,w,head⟩ := rem
    obtain ⟨B',next,p⟩ := advance h nd hub head
    have hi := support h.src (show x ∈ A i by simp [head])
    have eq : mass ns A = mass ns (setL A i w) + 1 := by
      have k := mass_set (A := A) nd hi w
      rw [head,List.length_cons] at k
      omega
    rw [eq,Nat.succ_mul,Nat.add_comm]
    exact p.trans (settle next nd hub)
  have same : join A B = B := by
    funext i
    cases e : A i with
    | nil => simp [join,e]
    | cons x w => exact False.elim (rem ⟨i,x,w,e⟩)
  have equal : mass ns B = mass ns C := by
    simpa only [same,mass,ids,List.length_map] using h.perm.length_eq
  have finish : B = C := by
    funext i
    by_cases hi : i ∈ ns
    · exact mass_eq h.order equal i hi
    rw [h.settled _ hi,h.target _ hi]
  rw [same,finish]
  exact .idle
termination_by mass ns A
decreasing_by omega

theorem Hub.linear (hub : Hub E ns) (nd : ns.Nodup)
    (a : Clean ns A) (c : domain ns C) (same : (ids ns A).Perm (ids ns C)) :
    Plan E (mass ns A * 4) A C := by
  have e : join A (fun _ => []) = A := by funext i; simp [join]
  have h : Settling ns A (fun _ => []) C :=
    ⟨a.1,fun _ _ => rfl,c,fun _ => List.nil_sublist _,by rw [e]; exact a.2,by rwa [e]⟩
  simpa only [e] using settle h nd hub

end Qwe.Rauzy.Markers
