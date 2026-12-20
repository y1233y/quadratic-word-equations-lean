import Qwe.Strand
import Qwe.Systems

/-! Occurrences and the two partitions of the expanded paths in §4.4. -/
namespace Qwe.Dual

abbrev Occ := Port (Nat × Nat) Nat

def untag : Occ → Sym
  | .inl (a,_) => .con a
  | .inr (x,_) => .var x

abbrev Rows := List (List Occ × List Occ)

def forget (r : Rows) : System := r.map (Prod.map (List.map untag) (List.map untag))

def seams (u : List Occ) := u.zip u.tail

def joints (r : Rows) := r.flatMap (fun e => seams e.1 ++ seams e.2)

def marks (r : Rows) := r.flatMap (fun e => e.1 ++ e.2)

/-- Two slot partitions of the same vertex and edge sets. Each pair
    in F or G goes from its right slot to the paired left slot. -/
structure Net (r : Rows) (xs : List Nat) where
  V : List Nat
  E : List Nat
  ndV : V.Nodup
  ndE : E.Nodup
  lab : Nat → Nat
  name : Nat → Nat
  tip : Nat → Bool → Nat
  F : List (Nat × Nat)
  G : List (Nat × Nat)
  beginV : Occ → Nat
  endV : Occ → Nat
  beginE : Nat → Nat
  endE : Nat → Nat
  fib : V.Perm (r.map (fun e => (e.1.map beginV).headD 0) ++ F.map Prod.snd)
  fie : V.Perm (r.map (fun e => (e.1.reverse.map endV).headD 0) ++ F.map Prod.fst)
  gib : E.Perm (xs.map beginE ++ G.map Prod.snd)
  gie : E.Perm (xs.map endE ++ G.map Prod.fst)
  start : ∀ e ∈ r, (e.1.map beginV).headD 0 = (e.2.map beginV).headD 0
  stop : ∀ e ∈ r, (e.1.reverse.map endV).headD 0 = (e.2.reverse.map endV).headD 0
  join : ∀ j ∈ joints r, (endV j.1,beginV j.2) ∈ F
  con : ∀ c : Nat × Nat, Sum.inl c ∈ marks r →
    beginV (.inl c) = endV (.inl c) ∧ lab (beginV (.inl c)) = c.1
  var : ∀ x ∈ xs, name (beginE x) = x ∧ name (endE x) = x ∧
    ∀ b, tip (beginE x) b = beginV (.inr (x,b)) ∧ tip (endE x) b = endV (.inr (x,b))
  hit : ∀ p ∈ G, name p.1 = name p.2 ∧ ∀ b, (tip p.1 b,tip p.2 b) ∈ F
  same : ∀ e ∈ E, lab (tip e false) = lab (tip e true)

end Qwe.Dual
