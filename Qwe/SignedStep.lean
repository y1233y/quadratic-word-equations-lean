import Qwe.Bridge

/-!
# Signed elementary steps (§5.1)

An equation is distinguished by placing it first. A reversal of the roles
of the two rows swaps *all* equations while expressing the rule, because
balance is measured across the whole system. Transfer describes exactly
one symbol crossing from the opposing head to the other copy of an
internal winner. The length of the row includes constants and gaps.
-/
namespace Qwe.Signed

def span (e : Row × Row) := e.1.length + e.2.length
def flipAll (s : Sys) := s.map Prod.swap

inductive Move : (Row × Row) → Sys → (Row × Row) → Sys → Prop where
  | erase {x : Nat} {b : Bool} {u v : Row} {s : Sys} :
      Move ((.var x,b) :: u,v) s
        (replaceRow (remove x) u,replaceRow (remove x) v) (replaceSys (remove x) s)
  | cancel {a : Nat} {b : Bool} {u v : Row} {s : Sys} :
      Move ((.con a,b) :: u,(.con a,b) :: v) s (u,v) s
  | extend {x : Nat} {b : Bool} {y : Token} {u v : Row} {s : Sys}
      (hy : y.1 ≠ .var x) :
      Move ((.var x,b) :: u,y :: v) s
        ((.var x,b) :: replaceRow (prepend x b [y]) u,replaceRow (prepend x b [y]) v)
        (replaceSys (prepend x b [y]) s)
  | flip {e f : Row × Row} {s t : Sys} (m : Move e s f t) :
      Move e.swap (flipAll s) f.swap (flipAll t)

inductive Transfer : (Row × Row) → (Row × Row) → Prop where
  | positive {x : Nat} {b : Bool} {y : Token} {u v w : Row}
      (hy : y.1 ≠ .var x) (hu : Free x u) (hv : Free x v) (hw : Free x w) :
      Transfer ((.var x,b) :: u, y :: (v ++ (.var x,b) :: w))
        ((.var x,b) :: u, v ++ y :: (.var x,b) :: w)
  | negative {x : Nat} {b : Bool} {y : Token} {u v w : Row}
      (hy : y.1 ≠ .var x) (hu : Free x u) (hv : Free x v) (hw : Free x w) :
      Transfer ((.var x,b) :: u, y :: (v ++ (.var x,!b) :: w))
        ((.var x,b) :: u, v ++ (.var x,!b) :: (y.1,!y.2) :: w)
  | flip {e f : Row × Row} (m : Transfer e f) : Transfer e.swap f.swap

inductive Segment : (Row × Row) → (Row × Row) → Prop where
  | refl (e : Row × Row) : Segment e e
  | cons {e f q : Row × Row} : Transfer e f → Segment f q → Segment e q

def ShortenSegments (K p : Nat) : Prop :=
  ∀ (e f : Row × Row) (s : Sys), Balanced (e::s) → Segment e f →
    ∃ k, Derivation (e::s) (f::s) k ∧ k ≤ K * (span e + 1)^p

@[simp] theorem span_swap (e : Row × Row) : span e.swap = span e := Nat.add_comm _ _

theorem Transfer.span_eq {e f : Row × Row} (m : Transfer e f) : span f = span e := by
  induction m with
  | positive | negative => simp [span,Nat.add_assoc]
  | flip _ ih => simpa using ih

theorem Segment.span_eq {e f : Row × Row} (m : Segment e f) : span f = span e := by
  induction m with
  | refl => rfl
  | cons a _ ih => exact ih.trans a.span_eq

def count (x : Nat) (u : Row) := occ x (u.map Prod.fst)
def L (x : Nat) (s : Sys) := count x (s.flatMap Prod.fst)
def R (x : Nat) (s : Sys) := count x (s.flatMap Prod.snd)
def bit (x : Nat) (y : Token) := if y.1 = .var x then 1 else 0

@[simp] theorem count_nil (i : Nat) : count i [] = 0 := rfl
@[simp] theorem count_cons (i : Nat) (a : Token) (v : Row) :
    count i (a::v) = bit i a + count i v := rfl
@[simp] theorem count_append (i : Nat) (u v : Row) :
    count i (u ++ v) = count i u + count i v := by simp [count]

@[simp] theorem L_cons (x : Nat) (e : Row × Row) (s : Sys) :
    L x (e::s) = count x e.1 + L x s := count_append _ _ _
@[simp] theorem R_cons (x : Nat) (e : Row × Row) (s : Sys) :
    R x (e::s) = count x e.2 + R x s := count_append _ _ _

theorem Balanced.bounds {s : Sys} (h : Balanced s) (x : Nat) :
    L x s = R x s ∧ L x s ≤ 1 := by
  have hx : (L x s = 0 ∧ R x s = 0) ∨ (L x s = 1 ∧ R x s = 1) := h x
  omega

theorem balanced_of_bounds {s : Sys} (h : ∀ x, L x s = R x s ∧ L x s ≤ 1) :
    Balanced s := by
  intro x
  change (L x s = 0 ∧ R x s = 0) ∨ (L x s = 1 ∧ R x s = 1)
  have := h x
  omega

theorem zero_iff_free (x : Nat) (u : Row) : count x u = 0 ↔ Free x u := by
  induction u with
  | nil => simp [Free]
  | cons y u ih =>
    rw [count_cons,Nat.add_eq_zero_iff,ih]
    simp [Free,bit]

theorem find_token {x : Nat} {u : Row} (h : 0 < count x u) :
    ∃ (b : Bool) (v w : Row), u = v ++ (.var x,b) :: w := by
  have hit : ¬ Free x u := by rw [← zero_iff_free]; omega
  simp only [Free,Classical.not_forall,Classical.not_not] at hit
  obtain ⟨⟨a,b⟩,mem,eq⟩ := hit
  change a = .var x at eq
  subst a
  exact ⟨b,List.mem_iff_append.mp mem⟩

theorem free_of_zero {x : Nat} {s : Sys} (l : L x s = 0) (r : R x s = 0) :
    FreeSys x s := by
  intro e he
  exact ⟨fun a ma => (zero_iff_free x _).mp l a (List.mem_flatMap.mpr ⟨e,he,ma⟩),
         fun a ma => (zero_iff_free x _).mp r a (List.mem_flatMap.mpr ⟨e,he,ma⟩)⟩

@[simp] theorem size_cons (e : Row × Row) (s : Sys) :
    size (e::s) = span e + size s + 1 := by
  simp only [size,span,List.length_cons,List.map_cons,List.sum_cons]
  omega

@[simp] theorem flip_cons (e : Row × Row) (s : Sys) :
    flipAll (e::s) = e.swap :: flipAll s := rfl
@[simp] theorem flip_flip (s : Sys) : flipAll (flipAll s) = s := by
  induction s <;> simp_all [flipAll]
@[simp] theorem flip_len (s : Sys) : (flipAll s).length = s.length := List.length_map _
@[simp] theorem flip_size (s : Sys) : size (flipAll s) = size s := by
  induction s with
  | nil => rfl
  | cons e s ih => rw [flip_cons,size_cons,span_swap,ih,size_cons]
@[simp] theorem L_flip (x : Nat) (s : Sys) : L x (flipAll s) = R x s := by
  simp [L,R,flipAll,List.flatMap_map]
@[simp] theorem R_flip (x : Nat) (s : Sys) : R x (flipAll s) = L x s := by
  simp [L,R,flipAll,List.flatMap_map]

theorem Balanced.flip {s : Sys} (bal : Balanced s) : Balanced (flipAll s) := by
  apply balanced_of_bounds
  intro x
  rw [L_flip,R_flip]
  have := bal.bounds x
  omega

theorem Solves.flip {h : Assignment} {s : Sys} (sol : Solves h s) :
    Solves h (flipAll s) := by
  intro e he
  obtain ⟨a,m,rfl⟩ := List.mem_map.mp he
  exact (sol _ m).symm

theorem Solves.H_flip {h : Assignment} {s : Sys} (sol : Solves h s) :
    H h (flipAll s) = H h s := by
  unfold H flipAll
  rw [List.map_map]
  congr 1
  apply List.map_congr_left
  intro e he
  exact congrArg List.length (sol _ he).symm

end Qwe.Signed
