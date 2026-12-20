import Qwe.PositiveClassify
import Qwe.EntryBase

/-! Simultaneous switches on positive standard pairs. -/
namespace Qwe.Rauzy.Plain
variable {x y k p q i j : Nat} {u v w z a b c d r s t : Row}

theorem switch (p q x y : Nat) (a b c d e f : Row) :
    Walk 4 (p::(a ++ x::(b ++ y::(c ++ [q])))) (q::(d ++ x::(e ++ y::(f ++ [p]))))
      (p::(a ++ y::(c ++ x::(b ++ [q])))) (q::(d ++ y::(f ++ x::(e ++ [p])))) := by
  have one : Walk 1 (p::(a ++ x::(b ++ y::(c ++ [q])))) (q::(d ++ x::(e ++ y::(f ++ [p]))))
      (p::(a ++ x::(b ++ y::(c ++ [q])))) (y::(f ++ q::(d ++ x::(e ++ [p])))) := by
    simpa using Walk.top p (a ++ x::(b ++ y::(c ++ [q]))) (q::(d ++ x::e)) (y::f) []
  have two : Walk 1 (p::(a ++ x::(b ++ y::(c ++ [q])))) (y::(f ++ q::(d ++ x::(e ++ [p]))))
      (x::(b ++ p::(a ++ y::(c ++ [q])))) (y::(f ++ q::(d ++ x::(e ++ [p])))) := by
    simpa using Walk.bottom y (f ++ q::(d ++ x::(e ++ [p]))) (p::a) (x::b) (c ++ [q])
  have three : Walk 1 (x::(b ++ p::(a ++ y::(c ++ [q])))) (y::(f ++ q::(d ++ x::(e ++ [p]))))
      (x::(b ++ p::(a ++ y::(c ++ [q])))) (q::(d ++ y::(f ++ x::(e ++ [p])))) := by
    simpa using Walk.top x (b ++ p::(a ++ y::(c ++ [q]))) (y::f) (q::d) (e ++ [p])
  have four : Walk 1 (x::(b ++ p::(a ++ y::(c ++ [q])))) (q::(d ++ y::(f ++ x::(e ++ [p]))))
      (p::(a ++ y::(c ++ x::(b ++ [q])))) (q::(d ++ y::(f ++ x::(e ++ [p])))) := by
    simpa using Walk.bottom q (d ++ y::(f ++ x::(e ++ [p]))) (x::b) (p::(a ++ y::c)) []
  exact ((one.join two).join three).join four

namespace Check

def find (x : Nat) : Row → Option (Row × Row)
  | [] => none
  | i::l => if i = x then some ([],l) else do
      let (a,b) ← find x l
      return (i::a,b)

theorem found (h : find x u = some (a,b)) : u = a ++ x::b := by
  induction u generalizing a b with
  | nil => contradiction
  | cons i u ih =>
    rw [find] at h
    split at h
    · cases h; subst i; rfl
    · cases e : find x u with
      | none => rw [e] at h; contradiction
      | some p =>
        rcases p with ⟨p,q⟩
        rw [e] at h
        cases h
        exact congrArg (List.cons i) (ih e)

def jump (x y : Nat) (a : Row) : Option Row := do
  let (l,r) ← find x a
  let (m,t) ← find y r
  return l ++ y::(t ++ x::m)

theorem jump_ok (h : jump x y a = some b) :
    ∃ l m t, a = l ++ x::(m ++ y::t) ∧ b = l ++ y::(t ++ x::m) := by
  unfold jump at h
  cases e : find x a with
  | none => rw [e] at h; contradiction
  | some r =>
    obtain ⟨l,r⟩ := r
    rw [e] at h
    change (do let (m,t) ← find y r; return l ++ y::(t ++ x::m)) = _ at h
    cases f : find y r with
    | none => rw [f] at h; contradiction
    | some t =>
      obtain ⟨m,t⟩ := t
      rw [f] at h
      cases h
      exact ⟨l,m,t,by rw [found e,found f],rfl⟩

/-- Each command uses two octal digits. Zero marks the end. -/
def play (x : Nat) : Nat → Nat → Row → Row → Bool
  | 0,_,a,_ => a.head? == some x
  | k+1,r,a,b =>
    if r = 0 then a.head? == some x else
    match jump (r % 8) ((r/8) % 8) a, jump (r % 8) ((r/8) % 8) b with
    | some c,some d => play x k (r/64) c d
    | _,_ => false

def agrees (a b : Row) (x y : Nat) :=
  decide (a.idxOf x < a.idxOf y) == decide (b.idxOf x < b.idxOf y)

def pattern (a b : Row) :=
  a.any fun x => (a.any fun i => !agrees a b x i) &&
    a.any fun y => agrees a b x y &&
      a.any fun z => agrees a b x z && !agrees a b y z

theorem pattern_true (h : Pattern.Six a b) : pattern a b = true := by
  obtain ⟨x,m,⟨i,mi,hi⟩,y,my,z,mz,l,r,n⟩ := h
  have aux (x y : Nat) : agrees a b x y = true ↔ Pattern.Same a b x y := by
    simp [agrees,Pattern.Same]
  unfold pattern
  exact List.any_eq_true.mpr ⟨x,m,(Bool.and_eq_true _ _).mpr
    ⟨List.any_eq_true.mpr ⟨i,mi,by simp [←Bool.not_eq_true,aux,hi]⟩,
    List.any_eq_true.mpr ⟨y,my,(Bool.and_eq_true _ _).mpr ⟨(aux _ _).mpr l,
      List.any_eq_true.mpr ⟨z,mz,(Bool.and_eq_true _ _).mpr ⟨(aux _ _).mpr r,
        by simp [←Bool.not_eq_true,aux,n]⟩⟩⟩⟩⟩⟩

def ok (a b : Row) (i x r : Nat) :=
  if after x b == some i then true else play x 4 r a b

def check (a b : Row) (c : Row) : Bool :=
  match c with
  | [] => !pattern a b
  | _::_ => a.all fun x => ok a b 1 x (c[x-1]?.getD 0)

def verify (a : Row) : List Row → List Row → Bool
  | [],[] => true
  | b::bs,c::cs => check a b c && verify a bs cs
  | _,_ => false

def Covers (a : Row) (bs : List Row) :=
  ∀ b ∈ bs, Pattern.Six a b → ∀ x ∈ a, after x b ≠ some 1 → ∃ r, play x 4 r a b = true

theorem checked {bs cs : List Row} (h : verify a bs cs = true) : Covers a bs := by
  induction bs generalizing cs with
  | nil => simp [Covers]
  | cons b bs ih =>
    cases cs with
    | nil => contradiction
    | cons c cs =>
      obtain ⟨l,t⟩ := (Bool.and_eq_true _ _).mp h
      intro r mr s x mx n
      rcases List.mem_cons.mp mr with rfl | m
      · cases c with
        | nil => simp [check,pattern_true s] at l
        | cons i c =>
          rw [check] at l
          have e := List.all_eq_true.mp l _ mx
          simp [ok,n] at e
          exact ⟨_,e⟩
      · exact ih t _ m s _ mx n

theorem merge {bs cs : List Row} (l : Covers a bs) (r : Covers a cs) :
    Covers a (bs ++ cs) := by
  intro b m
  exact (List.mem_append.mp m).elim (l b) (r b)

end Check
end Qwe.Rauzy.Plain
