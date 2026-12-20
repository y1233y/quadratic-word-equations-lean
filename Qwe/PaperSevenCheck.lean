import Qwe.SevenCheck

/-! Exchange witnesses for §9.1. A node is a normalized signed row
in the forest of five-name exchanges on the seven-name board. For
each tree edge we replay the lifted moves in both directions on the
seven names. The same certificate for a parent is shared by its
children. The list of input rows is computed independently in Lean. -/
namespace Qwe.Rauzy.Seven.Exchange
open Inversion Finite Promote.Check

variable {p q r : Local.Row} {b : Bool}

private theorem concatenate {i j : Nat} (a : Local.Path p i q) (z : Local.Path q j r) :
    Local.Path p (j+i) r := by
  induction a with
  | stop => exact z
  | step e _ ih => exact .step e (ih z)

/-- Both directions end at the required normalized row. -/
def Route (p : Local.Row) (b : Bool) :=
  ∃ i j, Local.Path p i (rep b) ∧ Local.Path (rep b) j p

theorem root (b : Bool) : Route (rep b) b := ⟨_,_,.stop _,.stop _⟩

theorem branch (u v : Nat) (toParent : Route q b)
    (check : Local.replay p (bits 48 u) = some q ∧ Local.replay q (bits 48 v) = some p) :
    Route p b := by
  obtain ⟨i,j,x,y⟩ := toParent
  exact ⟨_,_,concatenate (Local.replay_path check.1) x,concatenate y (Local.replay_path check.2)⟩

abbrev Target := Local.Row × Bool
inductive Routes : List Target → Prop where
  | nil : Routes []
  | cons {p : Local.Row} {b : Bool} {l : List Target} : Route p b → Routes l → Routes ((p,b)::l)

def Outcome (p : Local.Row) := Full (mat (state p)) (names (state p).1) → ∃ b, Route p b

/-- A zero requests the next route certificate. A nonzero entry is a
witness of singularity, which rules out a single alternating cycle. -/
def verify : List Local.Row → List Nat → List Target → Bool
  | [], [], [] => true
  | p::ps, 0::cs, (q,_)::ts => (p == q) && verify ps cs ts
  | p::ps, (n+1)::cs, ts =>
    nonzeroKernel (mat (state p)) (names (state p).1) (fun i => (n+1).testBit i) &&
      verify ps cs ts
  | _, _, _ => false

private theorem sound {ps : List Local.Row} {cs : List Nat} {ts : List Target}
    (h : Routes ts) (yes : verify ps cs ts = true) :
    ∀ p ∈ ps, Outcome p := by
  induction ps generalizing cs ts with
  | nil => simp
  | cons p ps ih =>
    have step : Outcome p ∧ ∀ x ∈ ps, Outcome x := by
      cases cs with
      | nil => cases h <;> contradiction
      | cons n cs =>
        cases n with
        | zero =>
          cases h with
          | nil => contradiction
          | cons path tail =>
            rw [verify,Bool.and_eq_true,beq_iff_eq] at yes
            exact ⟨fun _ => ⟨_,yes.1.symm ▸ path⟩,ih tail yes.2⟩
        | succ n =>
          rw [verify,Bool.and_eq_true] at yes
          exact ⟨fun full => False.elim (singular yes.1 full),ih (cs := cs) h yes.2⟩
    intro x m
    rcases List.mem_cons.mp m with rfl|m
    · exact step.1
    · exact step.2 x m

def Checked (ls : List (List Nat)) (a b k : Nat) :=
  (∀ p ∈ ls.flatMap rows, Outcome p) ∧
    ∃ pieces : List (List (List Nat) × List Nat × List Target),
      pieces.flatMap Prod.fst = ls ∧
      (∀ w ∈ pieces, Routes w.2.2 ∧ verify (w.1.flatMap rows) w.2.1 w.2.2 = true) ∧
      (pieces.flatMap fun w => w.2.2).countP (fun c => !c.2) = a ∧
      (pieces.flatMap fun w => w.2.2).countP Prod.snd = b ∧
      (pieces.flatMap fun w => w.2.1).countP (· != 0) = k ∧
      (ls.flatMap rows).length = a+b+k

theorem checked {ls : List (List Nat)} {a b k : Nat} (cs : List Nat) {ts : List Target}
    (routes : Routes ts) (check : verify (ls.flatMap rows) cs ts = true ∧
      ts.countP (fun c => !c.2) = a ∧ ts.countP Prod.snd = b ∧
      cs.countP (· != 0) = k ∧ (ls.flatMap rows).length = a + b + k) : Checked ls a b k := by
  refine ⟨sound routes check.1,[(ls,cs,ts)],by simp,?_,?_⟩
  · intro w m
    rw [List.mem_singleton.mp m]
    exact ⟨routes,check.1⟩
  · simpa using check.2

theorem merge {ls ms : List (List Nat)} {a b c x y z : Nat}
    (u : Checked ls a b c) (v : Checked ms x y z) :
    Checked (ls ++ ms) (a+x) (b+y) (c+z) := by
  obtain ⟨p,ps,h,i,j,k,l,m⟩ := u
  obtain ⟨q,qs,e,f,g,r,s,t⟩ := v
  refine ⟨?_,ps ++ qs,by rw [List.flatMap_append,h,e],?_,?_,?_,?_,?_⟩
  · intro a ha
    rw [List.flatMap_append,List.mem_append] at ha
    exact ha.elim (p a) (q a)
  · intro a ha
    exact (List.mem_append.mp ha).elim (i a) (f a)
  · rw [List.flatMap_append,List.countP_append,j,g]
  · rw [List.flatMap_append,List.countP_append,k,r]
  · rw [List.flatMap_append,List.countP_append,l,s]
  · rw [List.flatMap_append,List.length_append,m,t]; omega

end Qwe.Rauzy.Seven.Exchange
