import Qwe.AssemblyLoops
import Qwe.RauzyCore

/-! §13.3. The two directed ends of a list are represented by Booleans.
A marker has a persistent identity and a sign in the reference reading.
The relation E i e j f records the two head directions on a contracted edge.
A transfer deletes from end e of i and inserts anywhere in j. -/
namespace Qwe.Rauzy.Markers

abbrev Token := Nat × Bool
abbrev Word := List Token
abbrev Lists := Nat → Word
abbrev Port := Nat × Bool
abbrev Graph := Nat → Bool → Nat → Bool → Prop

def setL (B : Lists) (i : Nat) (w : Word) : Lists := fun j => if j = i then w else B j

@[simp] theorem setL_same (B : Lists) (i : Nat) (w : Word) : setL B i w i = w := by
  simp [setL]

@[simp] theorem setL_other {i j : Nat} (h : j ≠ i) (B : Lists) (w : Word) :
    setL B i w j = B j := by simp [setL,h]

@[simp] theorem setL_over (B : Lists) (i : Nat) (w z : Word) :
    setL (setL B i w) i z = setL B i z := by
  funext j; by_cases h : j = i <;> simp [setL,h]

@[simp] theorem setL_old (B : Lists) (i : Nat) : setL B i (B i) = B := by
  funext j; by_cases h : j = i <;> simp [setL,h]

def put (e : Bool) (x : Token) (w : Word) := if e then w ++ [x] else x::w

def Slot (w : Word) (x : Token) (z : Word) : Prop :=
  ∃ u v, w = u ++ v ∧ z = u ++ x::v

theorem at_end (e : Bool) (x : Token) (w : Word) : Slot w x (put e x w) := by
  cases e
  · exact ⟨[],w,rfl,rfl⟩
  · exact ⟨w,[],by simp,rfl⟩

def Arrow (E : Graph) (p q : Port) : Prop :=
  ∃ e f, E p.1 e q.1 f ∧ (p.2 ^^ e) = (q.2 ^^ f)

abbrev Route (E : Graph) (p q : Port) := ∃ l, Assembly.Hops (Arrow E) p l q

def Route0 (E : Graph) (p q : Port) := p = q ∨ Route E p q

def Active (E : Graph) (i : Nat) := ∃ e j f, E i e j f

structure Network (E : Graph) (ns : List Nat) : Prop where
  names : ∀ {i e j f}, E i e j f → i ∈ ns ∧ j ∈ ns ∧ i ≠ j
  cycle : ∀ {i}, Active E i → ∀ b, Route E (i,b) (i,b)

inductive Shift (E : Graph) : Lists → Lists → Prop where
  | one {B : Lists} {x i j : Nat} {e f a b : Bool} {z : Word}
      (edge : E i e j f) (sign : (a ^^ e) = (b ^^ f)) (slot : Slot (B j) (x,b) z) :
      Shift E (setL B i (put e (x,a) (B i))) (setL B j z)

inductive Plan (E : Graph) : Nat → Lists → Lists → Prop where
  | idle {B : Lists} {n : Nat} : Plan E n B B
  | step {A B C : Lists} {n : Nat} : Shift E A B → Plan E n B C → Plan E (n+1) A C

variable {E : Graph} {ns : List Nat} {A B C : Lists} {n m i j x : Nat} {p q : Port}

theorem Plan.mono (h : Plan E n A B) (le : n ≤ m) : Plan E m A B := by
  induction h generalizing m with
  | idle => exact .idle
  | step a _ ih =>
    cases m with
    | zero => omega
    | succ m => exact .step a (ih (by omega))

theorem Plan.trans (h : Plan E n A B) (k : Plan E m B C) : Plan E (n+m) A C := by
  induction h with
  | idle => exact k.mono (by omega)
  | step a _ ih => rw [Nat.succ_add]; exact .step a (ih k)

private theorem reach {l : List Port} (h : Assembly.Hops (Arrow E) p l q) :
    ∃ e, ∀ (B : Lists) (x : Nat) (w : Word), Slot (B q.1) (x,q.2) w →
      Plan E (l.length + 1) (setL B p.1 (put e (x,p.2) (B p.1))) (setL B q.1 w) := by
  induction h with
  | done a =>
    obtain ⟨e,f,g,s⟩ := a
    exact ⟨e,fun _ _ _ w => .step (.one g s w) .idle⟩
  | via a _ ih =>
    obtain ⟨e,f,g,s⟩ := a
    obtain ⟨e',tail⟩ := ih
    exact ⟨e,fun B x w y => .step (.one g s (at_end e' _ _)) (tail B x w y)⟩

/-- Erase the prefix up to a repeated source, if present. Keeping
the last step is essential for a nonempty return to the source. -/
private theorem tail_from {u : List Port} {z : Port}
    (h : Assembly.Hops (Arrow E) p u q) (nd : u.Nodup) (hz : z ∈ u) :
    ∃ l, (z::l).Nodup ∧ Assembly.Hops (Arrow E) z l q := by
  induction h with
  | done => contradiction
  | via _ t ih =>
    rcases List.mem_cons.mp hz with rfl|hz
    · exact ⟨_,nd,t⟩
    · exact ih (List.nodup_cons.mp nd).2 hz

def width (ns : List Nat) := 2 * ns.length

/-- In the signed graph there are exactly two ports per name.
After erasing repetitions the start and all intermediate ports
are distinct, even when the final port is the start. -/
theorem Network.short_walk (net : Network E ns) (h : Route E p q) :
    ∃ u, Assembly.Hops (Arrow E) p u q ∧ u.length + 1 ≤ 2 * ns.length := by
  obtain ⟨l,r⟩ := h
  obtain ⟨u,_,nd,t⟩ := r.shorten
  have simple : ∃ w, (p::w).Nodup ∧ Assembly.Hops (Arrow E) p w q := by
    by_cases visit : p ∈ u
    · exact tail_from t nd visit
    · exact ⟨u,List.nodup_cons.mpr ⟨visit,nd⟩,t⟩
  clear r nd t
  obtain ⟨w,fresh,path⟩ := simple
  let pool := ns.map (fun k => (k,false)) ++ ns.map (fun k => (k,true))
  have start {a b : Port} (edge : Arrow E a b) : a ∈ pool := by
    obtain ⟨_,_,g,_⟩ := edge
    have hit := (net.names g).1
    cases a with
    | mk i d => cases d <;> simp [pool] at hit ⊢ <;> exact hit
  have inside : p :: w ⊆ pool := by
    clear fresh
    induction path with
    | done arc =>
      intro z hz
      exact (List.mem_singleton.mp hz).symm ▸ start arc
    | via arc _ ih =>
      intro z hz
      rcases List.mem_cons.mp hz with rfl|hz
      · exact start arc
      · exact ih hz
  have lim := fresh.length_le_of_subset inside
  simp [pool] at lim
  exact ⟨w,path,by omega⟩

theorem Network.send (net : Network E ns) (h : Route E p q) :
    ∃ e, ∀ (B : Lists) (x : Nat) (w : Word), Slot (B q.1) (x,q.2) w →
      Plan E (width ns) (setL B p.1 (put e (x,p.2) (B p.1))) (setL B q.1 w) := by
  obtain ⟨_,t,lim⟩ := net.short_walk h
  obtain ⟨e,move⟩ := reach t
  exact ⟨e,fun B x w slot => (move B x w slot).mono lim⟩

/-- Reinsert the head anywhere, with all other markers unchanged.
The first edge in a fixed name cycle is available with *both* carried
signs. Complement the signs along the entire route when necessary. -/
def flip (p : Port) : Port := (p.1,!p.2)

private theorem flipArrow (a : Arrow E p q) : Arrow E (flip p) (flip q) := by
  obtain ⟨e,f,h,g⟩ := a
  have k (b d : Bool) : ((!b) ^^ d) = !(b ^^ d) := by cases b <;> cases d <;> decide
  exact ⟨e,f,h,by simp [flip,k,g]⟩

theorem complement (r : Route E p q) : Route E (flip p) (flip q) := by
  obtain ⟨l,h⟩ := r
  induction h with
  | done a => exact ⟨_,.done (flipArrow a)⟩
  | via a _ ih =>
    obtain ⟨_,t⟩ := ih
    exact ⟨_,.via (flipArrow a) t⟩

def Reinsert (E : Graph) (i n : Nat) (e : Bool) :=
  ∀ (B : Lists) (x : Token) (w z : Word), Slot w x z →
    Plan E n (setL B i (put e x w)) (setL B i z)

theorem Network.reinsert (net : Network E ns) (act : Active E i) :
    ∃ e, Reinsert E i (width ns + 1) e := by
  obtain ⟨l,r⟩ := net.cycle act false
  have first : ∃ q e f, E i e q.1 f ∧ (false ^^ e) = (q.2 ^^ f) ∧ Route E q (i,false) := by
    cases r with
    | done a =>
      obtain ⟨_,_,g,_⟩ := a
      exact False.elim ((net.names g).2.2 rfl)
    | via a path =>
      obtain ⟨e,f,g,h⟩ := a
      exact ⟨_,e,f,g,h,_,path⟩
  obtain ⟨q,e,f,g,sg,tail⟩ := first
  refine ⟨e,?_⟩
  rintro B ⟨x,b⟩ w z slot
  have anySign : ∃ q, E i e q.1 f ∧ (b ^^ e) = (q.2 ^^ f) ∧ Route E q (i,b) := by
    cases b
    · exact ⟨q,g,sg,tail⟩
    · refine ⟨flip q,g,?_,complement tail⟩
      simp only [flip]
      revert sg
      exact (show ∀ c d b : Bool, (false ^^ c) = (b ^^ d) →
        (true ^^ c) = ((!b) ^^ d) by decide) _ _ _
  obtain ⟨u,edge,sign,left⟩ := anySign
  obtain ⟨side,travel⟩ := net.send left
  have last : Slot (setL B i w i) (x,b) z := by simpa
  have p := travel (setL B i w) x z last
  have t := Plan.step (Shift.one (B := setL B i w) (x := x) edge sign (at_end side _ _)) p
  simpa only [setL_same,setL_over] using t


/-- Read a list from the removal end of the fixed positive-sign walk. -/
def viewFrom (e : Bool) (w : Word) := if e then w.reverse else w

theorem Slot.viewFrom {w z : Word} {a : Token} (h : Slot w a z) (e : Bool) :
    Slot (Markers.viewFrom e w) a (Markers.viewFrom e z) := by
  obtain ⟨l,r,rfl,rfl⟩ := h
  cases e
  · exact ⟨l,r,rfl,rfl⟩
  · exact ⟨r.reverse,l.reverse,by simp [Markers.viewFrom],by simp [Markers.viewFrom]⟩

/-- Process the prefix in removal order. The as-yet untouched suffix
stays in front of the processed markers. In the induction step the
last marker x of the prefix is untouched until its own return trip,
which inserts it into its prescribed slot among the processed ones. -/
theorem Reinsert.sortPrefix (B : Lists) {e : Bool} (h : Reinsert E i n e)
    (r u v : Word) (p : r.reverse.Perm v) :
    Plan E (r.length*n) (setL B i (viewFrom e (r.reverse ++ u)))
      (setL B i (viewFrom e (u ++ v))) := by
  induction r generalizing u v with
  | nil =>
    have : v = [] := List.length_eq_zero_iff.mp (by simpa using p.length_eq.symm)
    subst v
    simp
    exact .idle
  | cons a r ih =>
    rw [List.reverse_cons] at p ⊢
    have q : (a::r.reverse).Perm v := (List.perm_append_singleton ..).symm.trans p
    obtain ⟨l,t,rfl⟩ := List.mem_iff_append.mp (q.mem_iff.mp List.mem_cons_self)
    have rest : r.reverse.Perm (l++t) := (q.trans List.perm_middle).cons_inv
    have pre := ih (a::u) _ rest
    have slot : Slot (u ++ (l ++ t)) a (u ++ (l ++ a::t)) :=
      ⟨u ++ l,t,by simp,by simp⟩
    have last := h B a _ _ (slot.viewFrom e)
    rw [List.length_cons,Nat.succ_mul,List.append_assoc,List.singleton_append]
    apply pre.trans
    rw [List.cons_append,show viewFrom e (a::(u ++ (l ++ t))) = put e a (viewFrom e (u ++ (l ++ t)))
      by cases e <;> simp [viewFrom,put]]
    exact last

/-- §13.3 Step 2. An arbitrary permutation of signed markers has
cost at most one bounded positive-sign trip per list element. -/
theorem Network.permute (net : Network E ns) (act : Active E i) (B : Lists)
    {u v : Word} (p : u.Perm v) :
    Plan E (u.length * (width ns + 1)) (setL B i u) (setL B i v) := by
  obtain ⟨e,h⟩ := net.reinsert act
  cases e
  · simpa [viewFrom] using h.sortPrefix B u.reverse [] v (by simpa using p)
  · simpa [viewFrom] using h.sortPrefix B u [] v.reverse
      ((List.reverse_perm _).trans (p.trans (List.reverse_perm _).symm))

end Qwe.Rauzy.Markers
