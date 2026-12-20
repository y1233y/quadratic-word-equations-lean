import Qwe.PositivePrepare

/-! In an exceptional standard pair, after omitting the first
middle name, every other letter is determined by the slot relation.
Two seed letters for the remaining word suffice. -/
namespace Qwe.Rauzy.Plain
variable {x y k p q i j l n : Nat} {u v w z a b c d r s t : Row}

def Follows (u v a : Row) :=
  ∀ l i j k r, a = l ++ i::j::k::r → Slot u v i k

theorem Follows.tail (h : Follows u v (x::a)) : Follows u v a :=
  fun l i j k r e => h (x::l) i j k r (by rw [e]; rfl)

theorem Follows.same (h : Basic (p::u) (q::v))
    (f : Follows (p::u) (q::v) a) (g : Follows (p::u) (q::v) b)
    (len : a.length = b.length) (first : a.take 2 = b.take 2) : a = b := by
  induction a generalizing b with
  | nil => exact (List.eq_nil_of_length_eq_zero len.symm).symm
  | cons x a ih =>
    cases b with
    | nil => simp at len
    | cons y b =>
      simp only [List.take_succ_cons,List.cons.injEq] at first
      obtain ⟨rfl,eq⟩ := first
      simp only [List.length_cons,Nat.add_right_cancel_iff] at len
      congr 1
      apply ih f.tail g.tail len
      cases a with
      | nil => rw [List.eq_nil_of_length_eq_zero len.symm]
      | cons j a =>
        cases b with
        | nil => simp at len
        | cons l b =>
          simp at eq
          subst l
          cases a with
          | nil => simp at len; rw [len]
          | cons i a =>
            cases b with
            | nil => simp at len
            | cons k b =>
              have same := Slot.unique h (f [] _ _ _ _ rfl) (g [] _ _ _ _ rfl)
              simp [same]

theorem after_adjacent (nd : u.Nodup) (e : u = a ++ x::y::b) : after x u = some y := by
  subst u
  have miss : x ∉ a := fun m => (List.nodup_append.mp nd).2.2 _ m _ List.mem_cons_self rfl
  rw [after_skip _ _ _ miss]
  simp [after]

theorem opposite (h : Basic u v) (e : u = b ++ a ++ c) (f : v = d ++ a.reverse ++ r) :
    Follows u v a := by
  rintro l i j k t rfl
  exact .inl ⟨j, after_adjacent (a := b ++ l) (b := k::(t ++ c)) h.nodup (by simp [e]),
    after_adjacent (a := d ++ t.reverse) (b := i::(l.reverse ++ r)) h.flip.nodup (by simp [f])⟩

/-- H and W can be treated uniformly, with one bit for the bottom order. -/
def adjusted (w : Bool) (a : Row) : Row := if w then a.take 1 ++ (a.drop 1).reverse else a.reverse

def Code (p q : Nat) (u v : Row) (key : Row × Bool) :=
  ∃ a, u = p::(a ++ [q]) ∧ v = q::(adjusted key.2 a ++ [p]) ∧ key.1 = a.take 3

theorem Exceptional.code (e : Exceptional u v) (f : Form p q u v) : ∃ key, Code p q u v key := by
  have head := f.heads
  rcases e with ⟨i,j,a,rfl,rfl⟩|⟨i,j,x,a,rfl,rfl⟩
  · simp at head; obtain ⟨rfl,rfl⟩ := head
    exact ⟨(a.take 3,false),a,rfl,rfl,rfl⟩
  · simp [twin] at head; obtain ⟨rfl,rfl⟩ := head
    exact ⟨((x::a).take 3,true),x::a,rfl,rfl,rfl⟩

theorem follows_adjusted (m : Bool)
    (h : Basic (p::(a ++ [q])) (q::(adjusted m a ++ [p]))) :
    Follows (p::(a ++ [q])) (q::(adjusted m a ++ [p])) (a.drop 1) := by
  cases m with
  | false =>
    have e := opposite (a := a) (b := [p]) (c := [q]) (d := [q]) (r := [p]) h rfl rfl
    cases a with
    | nil => exact e
    | cons x a => exact e.tail
  | true =>
    cases a with
    | nil => exact opposite (a := []) (b := [p]) (c := [q]) (d := [q]) (r := [p]) h rfl rfl
    | cons x a => exact opposite (a := a) (b := [p,x]) (c := [q]) (d := [q,x]) (r := [p]) h rfl rfl

theorem Code.rigid {key : Row × Bool} (c : Code p q u v key) (e : Code p q w z key)
    (h : Basic u v) (g : Basic w z) (len : u.length = w.length)
    (slots : ∀ i j, Slot u v i j ↔ Slot w z i j) : (u,v) = (w,z) := by
  obtain ⟨a,rfl,rfl,t⟩ := c
  obtain ⟨b,rfl,rfl,r⟩ := e
  have eq := t.symm.trans r
  have f := follows_adjusted key.2 h
  have g' := follows_adjusted key.2 g
  have same := f.same (b := b.drop 1) h (fun l i j k d he => (slots i k).mpr (g' l i j k d he))
    (by simp at len; simp [len]) (by
      have e := congrArg (List.drop 1) eq
      simpa [List.drop_take] using e)
  have ab : a = b := by
    cases a <;> cases b <;> simp_all only [List.take_succ_cons,List.take_nil,List.drop_succ_cons,
      List.cons.injEq,List.cons_ne_nil,List.drop_zero,reduceCtorEq]
  subst b; rfl

end Qwe.Rauzy.Plain
