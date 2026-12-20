import Qwe.PositiveInsert

/-! Two kinds of contraction use the same recursion. A diagonal
is removed globally. A prescribed slot is prepared independently in
each state. Both operations have a common inverse and give the same
smaller slot table. -/
namespace Qwe.Rauzy.Plain
variable {x y k p q i j l n : Nat} {u v w z a b c d r s t : Row}

def Form (p q : Nat) (u v : Row) := ∃ a b, u = p::(a ++ [q]) ∧ v = q::(b ++ [p])

theorem Form.std (f : Form p q u v) : StdForm u v := ⟨p,q,f⟩

theorem Form.cut (f : Form p q u v) (xp : x ≠ p) (xq : x ≠ q) :
    Form p q (Plain.cut x u) (Plain.cut x v) := by
  obtain ⟨a,b,rfl,rfl⟩ := f
  exact ⟨_,_,cut_form xp xq,cut_form xq xp⟩

theorem Form.heads (f : Form p q u v) : u.head? = some p ∧ v.head? = some q := by
  obtain ⟨a,b,rfl,rfl⟩ := f
  exact ⟨rfl,rfl⟩

theorem attach_slot (h : Basic u v) (f : Form p q u v) (mx : x ∉ u) (ix : i ≠ x) (jx : j ≠ x) :
    Slot (attach x p u) (attach x p v) i j ↔ Slot u v i j := by
  obtain ⟨a,b,rfl,rfl⟩ := f
  have left : attach x p (p::(a ++ [q])) = x::p::(a ++ [q]) := by
    have e := attach_miss x (List.nodup_cons.mp h.nodup).1
    simpa [attach,put] using e
  have nd := h.flip.nodup
  rw [←List.cons_append] at nd
  have miss : p ∉ q::b := fun m =>
    (List.nodup_append.mp nd).2.2 _ m _ List.mem_cons_self rfl
  have right : attach x p (q::(b ++ [p])) = (q::b) ++ [x,p] := by
    rw [←List.cons_append]
    have e := attach_miss x miss
    unfold attach at e ⊢
    rw [List.flatMap_append,e]
    simp [put]
  have r := rewire (x := j) (q := x) (q::b) [] miss jx.symm (by simp)
  have ne : after i (p::(a ++ [q])) ≠ some p := after_ne h.nodup
  have nx (d : x ∉ p::(a ++ [q])) : after i (p::(a ++ [q])) ≠ some x :=
    fun e => d (after_mem e).2
  rw [left,right]
  unfold Slot
  rw [after,ite_eq_right ix.symm,r]
  change ((∃ y, _ ∧ (if after j (q::(b ++ [p])) = some p then some x else
    after j (q::(b ++ [p]))) = some y) ∨ _ ) ↔ _
  by_cases e : after j (q::(b ++ [p])) = some p
  · simp [e,ne,nx mx]
  · simp [e,show after j (q::(b ++ [p])) ≠ some x from fun r => mx (h.perm.mem_iff.mpr (after_mem r).2)]

inductive Kind where
  | parallel
  | prescribed (j : Nat)

def Kind.up (m : Kind) (p x : Nat) (u : Row) :=
  match m with
  | .parallel => attach x p u
  | .prescribed _ => ins p x u

def Kind.down (m : Kind) (p x : Nat) (v : Row) :=
  match m with
  | .parallel => attach x p v
  | .prescribed j => ins j x v

def Kind.left (m : Kind) (p x i : Nat) :=
  match m with
  | .parallel => i
  | .prescribed _ => offset p x i

def Kind.right (m : Kind) (x i : Nat) :=
  match m with
  | .parallel => i
  | .prescribed j => offset j x i

theorem Kind.lift (m : Kind) (p x : Nat) (path : Walk k u v w z) :
    Walk k (m.up p x u) (m.down p x v) (m.up p x w) (m.down p x z) := by
  cases m with
  | parallel => exact path.lift x p
  | prescribed j => exact path.insert p j x

theorem Kind.slots (m : Kind) (h : Basic u v) (f : Form p q u v) (mx : x ∉ u)
    (ix : i ≠ x) (jx : j ≠ x) :
    Slot (m.up p x u) (m.down p x v) (m.left p x i) (m.right x j) ↔ Slot u v i j := by
  cases m with
  | parallel => exact attach_slot h f mx ix jx
  | prescribed j' => exact ins_slot mx (fun e => mx (h.perm.mem_iff.mpr e)) ix jx p j'

end Qwe.Rauzy.Plain
