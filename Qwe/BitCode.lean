import Qwe.Verifier

/-!
# Bit strings for a finite alphabet and a pair of words

The explicit alphabet is the range 0,...,k-1. The syntax is
* unary k, then two terminated words
* a word is a list of tokens, each prefixed with 1, followed by 0
* a token consists of a type bit and a unary identifier
* unary j is j one bits followed by 0.

There is no unit-time conversion of a potentially large binary integer.
The verifier reads the bits in order, taking one unary successor per 1.
All malformed input strings are rejected. Alphabet validation is separate.
-/
namespace Qwe.Bit

abbrev Stream := List Bool

def unary (n : Nat) := List.replicate n true ++ [false]

def ident : Sym → Nat
  | .var i | .con i => i

def tag : Sym → Bool
  | .var _ => true
  | .con _ => false

def symbol (b : Bool) (j : Nat) := if b then Sym.var j else Sym.con j

def word : Word → Stream
  | [] => [false]
  | x::xs => true :: tag x :: (unary (ident x) ++ word xs)

def input (k : Nat) (e : Eqn) := unary k ++ word e.1 ++ word e.2

def numeral : Stream → Option (Nat × Stream)
  | [] => none
  | false::xs => some (0,xs)
  | true::xs => (numeral xs).map fun p => (p.1+1,p.2)

theorem num_iff (k : Nat) (xs ys : Stream) :
    numeral xs = some (k,ys) ↔ xs = unary k ++ ys := by
  induction xs generalizing k with
  | nil => cases k <;> simp [numeral,unary,List.replicate_succ]
  | cons b xs ih =>
    cases b <;> cases k <;> simp [numeral,unary,List.replicate_succ,Option.map_eq_some_iff]
    all_goals first | grind | simpa [unary] using ih _

/-- Structural fuel avoids a termination test involving the unread suffix.
An input of length N never needs more than N+1 word-reader calls. -/
def readWord : Nat → Stream → Option (Word × Stream)
  | 0, _ => none
  | _+1, false::xs => some ([],xs)
  | f+1, true::b::xs =>
    match numeral xs with
    | some (j,ys) => (readWord f ys).map fun p => (symbol b j :: p.1,p.2)
    | none => none
  | _+1, _ => none

theorem read_sound {f : Nat} {xs ys : Stream} {w : Word} (h : readWord f xs = some (w,ys)) :
    xs = word w ++ ys := by
  induction f generalizing xs w with
  | zero => simp [readWord] at h
  | succ f ih =>
    match xs with
    | [] | [true] => simp [readWord] at h
    | false :: xs => simp [readWord] at h; simp [h.1,h.2,word]
    | true :: b :: xs =>
      cases en : numeral xs with
      | none => simp [readWord,en] at h
      | some p =>
        obtain ⟨j,z⟩ := p
        cases e : readWord f z with
        | none => simp [readWord,en,e] at h
        | some p =>
          obtain ⟨u,v⟩ := p
          simp only [readWord,en,e,Option.map_some,Option.some.injEq,Prod.mk.injEq] at h
          obtain ⟨rfl,rfl⟩ := h
          rw [(num_iff _ _ _).mp en, ih e]
          cases b <;> simp [word,symbol,tag,ident]

theorem read_ok (w : Word) (ys : Stream) (f : Nat) (enough : w.length < f) :
    readWord f (word w ++ ys) = some (w,ys) := by
  induction w generalizing f with
  | nil => cases f <;> first | contradiction | rfl
  | cons x w ih =>
    cases f with
    | zero => contradiction
    | succ f =>
      simp only [word,List.cons_append,List.append_assoc,readWord,
        (num_iff _ _ _).mpr rfl,ih f (by simp at enough; omega)]
      cases x <;> simp [tag,ident,symbol]

def parse (xs : Stream) : Option (Nat × Eqn) :=
  let f := xs.length + 1
  match numeral xs with
  | none => none
  | some (k,ys) =>
    match readWord f ys with
    | none => none
    | some (u,zs) =>
      match readWord f zs with
      | some (v,[]) => some (k,u,v)
      | _ => none

def Width (N : Nat) (e : Eqn) := ∀ x ∈ e.1 ++ e.2, ident x ≤ N

theorem word_length (w : Word) :
    w.length + 1 ≤ (word w).length ∧ ∀ a ∈ w, ident a ≤ (word w).length := by
  induction w with
  | nil => simp [word]
  | cons a w ih =>
    simp only [word,List.length_cons,List.length_append,unary,List.length_replicate]
    constructor
    · omega
    · intro x m
      rcases List.mem_cons.mp m with rfl|h
      · omega
      · have := ih.2 x h
        omega

theorem input_bound (k : Nat) (e : Eqn) :
    k + size e + 3 ≤ (input k e).length ∧ Width (input k e).length e := by
  have l := word_length e.1
  have r := word_length e.2
  simp only [input,List.length_append,unary,List.length_replicate,List.length_cons,List.length_nil]
  constructor
  · unfold size
    omega
  · intro x m
    rcases List.mem_append.mp m with h|h
    · have := l.2 x h
      omega
    · have := r.2 x h
      omega

theorem parse_iff (xs : Stream) (k : Nat) (e : Eqn) :
    parse xs = some (k,e) ↔ xs = input k e := by
  constructor
  · intro h
    unfold parse at h
    dsimp only at h
    split at h
    · contradiction
    next u ys eq =>
      split at h
      · contradiction
      next w zs a =>
        split at h
        next v b =>
          cases h
          rw [(num_iff _ _ _).mp eq,read_sound a,read_sound b]
          simp [input]
        · contradiction
  · rintro rfl
    have lim := (input_bound k e).1
    unfold size at lim
    let f := (input k e).length + 1
    have a : numeral (input k e) = some (k,word e.1 ++ word e.2) :=
      (num_iff _ _ _).mpr (List.append_assoc ..)
    have b := read_ok e.1 (word e.2) f (by unfold f; omega)
    have c := read_ok e.2 [] f (by unfold f; omega)
    rw [List.append_nil] at c
    simp only [parse,a,b,c,f]

theorem word_upper (w : Word) (N : Nat) (width : ∀ x ∈ w, ident x ≤ N) :
    (word w).length ≤ w.length * (N+3) + 1 := by
  induction w with
  | nil => simp [word]
  | cons x w ih =>
    specialize ih (fun y m => width y (List.mem_cons_of_mem _ m))
    have := width _ List.mem_cons_self
    simp only [word,List.length_cons,List.length_append,unary,List.length_replicate,List.length_nil,Nat.succ_mul]
    omega

theorem input_upper {e : Eqn} {N : Nat} (k : Nat) (width : Width N e) :
    (input k e).length ≤ size e * (N+3) + k + 3 := by
  have l := word_upper e.1 N (fun x m => width _ (List.mem_append_left _ m))
  have r := word_upper e.2 N (fun x m => width _ (List.mem_append_right _ m))
  simp only [input,List.length_append,unary,List.length_replicate,List.length_cons,List.length_nil,size,Nat.add_mul]
  omega

end Qwe.Bit
