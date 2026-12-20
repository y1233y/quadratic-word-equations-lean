import Qwe.MarkerLists

/-! §13.3 Step 3. Passive lists receive markers in exit order. Active lists
are only matched as multisets of signed markers until the final permutations. -/
namespace Qwe.Rauzy.Markers

variable {A B C U : Lists} {ns : List Nat} {E : Graph} {i j n m : Nat} {x : Token}

def To (E : Graph) (C : Lists) (i : Nat) (x : Token) : Prop :=
  Active E i ∧ ∃ j b, (x.1,b) ∈ C j ∧ Route0 E (i,x.2) (j,b)

def Matches (E : Graph) (i : Nat) (u v : Word) : Prop :=
  (∃ r, v.Perm (u ++ r)) ∧ (¬Active E i → u.Sublist v)

theorem Matches.receive {u v : Word} (h : Matches E i u v) (hx : x ∈ v)
    (miss : x ∉ u) : ∃ z, Slot u x z ∧ Matches E i z v ∧ (Active E i → z = x::u) := by
  by_cases act : Active E i
  · obtain ⟨r,p⟩ := h.1
    obtain ⟨l,t,rfl⟩ := List.mem_iff_append.mp
      ((List.mem_append.mp (p.mem_iff.mp hx)).resolve_left miss)
    refine ⟨x :: u,⟨[],u,rfl,rfl⟩,⟨⟨l ++ t,p.trans ?_⟩,fun n => (n act).elim⟩,fun _ => rfl⟩
    rw [List.cons_append,← List.append_assoc,← List.append_assoc u l t]
    exact List.perm_middle
  · obtain ⟨z,sl,q⟩ := place (h.2 act) hx miss
    exact ⟨z,sl,⟨q.exists_perm_append,fun _ => q⟩,fun a => (act a).elim⟩

structure Pending (E : Graph) (ns : List Nat) (A B C : Lists) : Prop where
  src : domain ns A
  settled : domain ns B
  target : domain ns C
  matched : ∀ i, Matches E i (B i) (C i)
  clean : (ids ns (join A B)).Nodup
  same : mass ns (join A B) = mass ns C
  route : ∀ i, ∀ x ∈ A i, To E C i x

theorem Shift.ids_eq (nd : ns.Nodup) (net : Network E ns) (h : Shift E A B) :
    (ids ns A).Perm (ids ns B) := by
  cases h with
  | one edge _ slot =>
    obtain ⟨hi,hj,_⟩ := net.names edge
    exact (pop_ids nd hi (at_end _ _ _)).trans (pop_ids nd hj slot).symm

theorem Plan.ids_eq (nd : ns.Nodup) (net : Network E ns) (h : Plan E n A B) :
    (ids ns A).Perm (ids ns B) := by
  induction h with
  | idle => exact .rfl
  | step m _ ih => exact (m.ids_eq nd net).trans ih

theorem join_left (A B : Lists) (i : Nat) (w : Word) :
    join (setL A i w) B = setL (join A B) i (w ++ B i) := by
  funext j
  by_cases eq : j = i <;> simp [join,setL,eq]

theorem join_right (A B : Lists) (i : Nat) (w : Word) :
    join A (setL B i w) = setL (join A B) i (A i ++ w) := by
  funext j
  by_cases eq : j = i <;> simp [join,setL,eq]

def transferFee (ns : List Nat) (m : Nat) := m * (width ns + 1) + width ns
def fee (ns : List Nat) (m : Nat) := transferFee ns m + (width ns + 1)

/-- Expose the selected marker by a source permutation before the short
signed walk. All intermediate lists are restored by Network.send. -/
theorem Network.deliver (net : Network E ns) (B : Lists) {a b : Bool} {v w : Word}
    {k : Nat} (path : Route E (i,a) (j,b)) (src : Slot (B i) (k,a) v)
    (dst : Slot (B j) (k,b) w) (le : (B i).length + 1 ≤ m) :
    Plan E (transferFee ns m) (setL B i v) (setL B j w) := by
  have act : Active E i := by
    obtain ⟨l,h⟩ := path
    cases h with
    | done g | via g _ =>
      obtain ⟨e,f,h,_⟩ := g
      exact ⟨e,_,f,h⟩
  obtain ⟨e,h⟩ := net.send path
  have perm := src.perm.trans (at_end e _ _).perm.symm
  exact ((net.permute act B perm).mono
    (Nat.mul_le_mul_right _ (Nat.le_trans (Nat.le_of_eq src.length) le))).trans (h B k w dst)

/-- Process the last pending marker of a source list. For a zero-length
walk it is already in place at the boundary with the delivered markers. -/
theorem Pending.advance (h : Pending E ns A B C) (nd : ns.Nodup) (net : Network E ns)
    {w : Word} (last : A i = w ++ [x]) :
    ∃ B', Pending E ns (setL A i w) B' C ∧
      Plan E (transferFee ns (mass ns C)) (join A B) (join (setL A i w) B') := by
  have hx : x ∈ A i := by simp [last]
  have hi := support h.src hx
  obtain ⟨active,j,b,hj',path⟩ := h.route i x hx
  have hj := support h.target hj'
  let R := setL A i w
  let base := join R B
  have st : join A B = setL base i (w ++ x :: B i) := by
    unfold base R
    rw [join_left,setL_over,show w ++ x :: B i = join A B i by simp [join,last],setL_old]
  have hs : Slot (base i) x (w ++ x :: B i) := by
    simp only [base,join,R,setL_same]
    exact ⟨w,_,rfl,rfl⟩
  have unique := h.clean
  rw [st] at unique
  have fresh := (List.nodup_cons.mp ((pop_ids nd hi hs).nodup unique)).1
  have miss : (x.1,b) ∉ B j :=
    fun m => fresh (id_mem (A := base) (x := (x.1,b)) hj (List.mem_append_right (R j) m))
  obtain ⟨z,sl,sub,front⟩ := (h.matched j).receive hj' miss
  have cap : (base i).length + 1 ≤ mass ns C := by
    rw [←h.same]
    have r := row_bound (A := join A B) hi
    simpa [base,join,R,last,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using r
  have p : Plan E (transferFee ns (mass ns C)) (join A B) (join R (setL B j z)) := by
    rw [st,join_right]
    rcases path with same|path
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj same
      rw [front active,show R i = w by simp [R]]
      exact .idle
    · exact net.deliver base path hs (sl.extend (R j)) cap
  have ord := p.ids_eq nd net
  refine ⟨setL B j z,⟨h.src.set hi,h.settled.set hj,h.target,?_,ord.nodup h.clean,?_,?_⟩,p⟩
  · intro a
    by_cases eq : a = j
    · subst a; rwa [setL_same]
    · rw [setL_other eq]; exact h.matched _
  · have eq : mass ns (join A B) = mass ns (join R (setL B j z)) := by
      simpa [mass,ids] using ord.length_eq
    exact eq.symm.trans h.same
  · intro a y hy
    apply h.route
    by_cases eq : a = i
    · subst a
      rw [setL_same] at hy
      rw [last]
      exact List.mem_append_left _ hy
    · rwa [setL_other eq] at hy

/-- Once no markers are pending, equality of total mass makes every
signed inclusion an equality of multisets. Only active lists need sorting. -/
theorem Network.finish (net : Network E ns) (l : List Nat)
    (matched : ∀ i, Matches E i (B i) (C i))
    (same : mass l B = mass l C) (off : ∀ i, i ∉ l → B i = C i) :
    Plan E (mass l C * (width ns + 1)) B C := by
  induction l generalizing B with
  | nil =>
    rw [show B = C by funext i; exact off i (by simp)]
    exact .idle
  | cons i l ih =>
    obtain ⟨⟨r,p⟩,passive⟩ := matched i
    have weak (w : List Nat) : mass w B ≤ mass w C := by
      induction w with
      | nil => exact Nat.le_refl _
      | cons j w hh =>
        obtain ⟨tail,q⟩ := (matched j).1
        have len := q.length_eq
        rw [List.length_append] at len
        simpa only [mass,List.flatMap_cons,List.length_append] using
          Nat.add_le_add (show (B j).length ≤ (C j).length by omega) hh
    have consMass (D : Lists) : mass (i::l) D = (D i).length + mass l D := by
      simp [mass]
    rw [consMass,consMass] at same
    have le := weak l
    have eq := p.length_eq
    rw [List.length_append] at eq
    have len : (B i).length = (C i).length := by omega
    have perm : (B i).Perm (C i) := by
      have : r = [] := List.length_eq_zero_iff.mp (by omega)
      simpa [this] using p.symm
    have first : Plan E ((C i).length * (width ns + 1)) B (setL B i (C i)) := by
      by_cases act : Active E i
      · simpa only [setL_old,len] using net.permute act B perm
      · rw [←(passive act).eq_of_length len,setL_old]; exact .idle
    rw [consMass,Nat.add_mul]
    apply first.trans
    apply ih
    · intro j
      by_cases e : j = i
      · subst j; rw [setL_same]
        exact ⟨⟨[],by simp⟩,fun _ => .refl _⟩
      · rw [setL_other e]; exact matched _
    · have stable (w : List Nat) : mass w (setL B i (C i)) = mass w B := by
        induction w with
        | nil => rfl
        | cons j w hh =>
          have sz : (setL B i (C i) j).length = (B j).length := by
            by_cases e : j = i <;> simp [setL,e,len]
          simp only [mass,List.flatMap_cons,List.length_append,sz] at hh ⊢
          rw [hh]
      rw [stable]; omega
    · intro j hj
      by_cases e : j = i
      · subst j; rw [setL_same]
      · rw [setL_other e]; exact off j (by simp [e,hj])

theorem Pending.solve {A B : Lists} (h : Pending E ns A B C) (nd : ns.Nodup)
    (net : Network E ns) :
    Plan E (mass ns A * transferFee ns (mass ns C) + mass ns C * (width ns + 1))
      (join A B) C := by
  by_cases rem : ∃ i x w, A i = w ++ [x]
  · obtain ⟨i,x,w,last⟩ := rem
    obtain ⟨B',next,p⟩ := h.advance nd net last
    have hi := support h.src (show x ∈ A i by simp [last])
    have eq : mass ns A = mass ns (setL A i w) + 1 := by
      have k := mass_set (A := A) nd hi w
      rw [last,List.length_append,List.length_singleton] at k
      omega
    rw [eq,Nat.succ_mul,Nat.add_comm (_ * _),Nat.add_assoc]
    exact p.trans (next.solve nd net)
  · have same : join A B = B := by
      funext i
      rcases List.eq_nil_or_concat (A i) with e|⟨w,x,e⟩
      · simp [join,e]
      · rw [List.concat_eq_append] at e
        exact False.elim (rem ⟨i,x,w,e⟩)
    have equal := h.same
    rw [same] at equal
    rw [same]
    exact (net.finish ns h.matched equal (fun i hi =>
      (h.settled i hi).trans (h.target i hi).symm)).mono (by omega)
termination_by mass ns A
decreasing_by omega

structure Flow (E : Graph) (ns : List Nat) (A C : Lists) : Prop where
  src : Clean ns A
  dst : domain ns C
  same : mass ns A = mass ns C
  passive : ∀ i, ¬Active E i → (A i).Sublist (C i)
  reach : ∀ i, Active E i → ∀ x ∈ A i, To E C i x

theorem Flow.solve (h : Flow E ns A C) (nd : ns.Nodup) (net : Network E ns) :
    Plan E (mass ns A * fee ns (mass ns A)) A C := by
  classical
  let U : Lists := fun i => if Active E i then A i else []
  let V : Lists := fun i => if Active E i then [] else A i
  have eq : join U V = A := by
    funext i; by_cases act : Active E i <;> simp [join,U,V,act]
  have rem : Pending E ns U V C := by
    refine ⟨?_,?_,h.dst,?_,eq.symm ▸ h.src.2,?_,?_⟩
    · intro i hi; simp [U,h.src.1 _ hi]
    · intro i hi; simp [V,h.src.1 _ hi]
    · intro i
      unfold V
      split
      · exact ⟨(List.nil_sublist _).exists_perm_append,fun _ => List.nil_sublist _⟩
      next n => exact ⟨(h.passive i n).exists_perm_append,fun _ => h.passive i n⟩
    · rw [eq,h.same]
    · intro i x m
      unfold U at m
      split at m
      next act => exact h.reach i act x m
      next => contradiction
  have step := rem.solve nd net
  rw [eq,←h.same] at step
  have sum := join_mass ns U V
  rw [eq] at sum
  unfold fee
  rw [Nat.mul_add]
  exact step.mono (Nat.add_le_add_right (Nat.mul_le_mul_right _ (show mass ns U ≤ mass ns A by omega)) _)

end Qwe.Rauzy.Markers
