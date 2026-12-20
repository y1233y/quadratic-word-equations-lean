import Qwe.PaperClosed

/-!
Independent checks against the statements in the manuscript. This file
imports the existing project without changing the proofs or their routes.
The MFCS language below uses the project's encoding AFTER numbering the
symbols. No equivalence of models of computation is assumed or proved.
-/

namespace StatementAudit
open Qwe

/-- The choice of unused letters in a supplied alphabet does not matter. -/
theorem alphabet_invariance {A B : List Nat} {e : Eqn}
    (a : AlphabetOn A e) (b : AlphabetOn B e) :
    SatOver A e ↔ SatOver B e :=
  (satOver_iff_sat a).trans (satOver_iff_sat b).symm

theorem acceptance {A : List Nat} {e : Eqn} (h : AlphabetOn A e) :
    SatOver A e ↔ Steps e ([],[]) := satOver_iff_accept h

/-- Theorem 1 with the size, image lengths and occurrence bounds expanded. -/
theorem systems :
    ∃ C : Nat, ∀ (A : List Nat) (s : List Eqn),
      (∀ e ∈ s, ∀ c, Sym.con c ∈ e.1 ++ e.2 → c ∈ A) →
      (∀ x, (s.map fun e => occ x e.1 + occ x e.2).sum ≤ 2) →
      (∃ h : Val, (∀ e ∈ s, eval h e.1 = eval h e.2) ∧
        ∀ x c, c ∈ h x → c ∈ A) →
      ∃ h : Val, (∀ e ∈ s, eval h e.1 = eval h e.2) ∧
        (∀ x c, c ∈ h x → c ∈ A) ∧
        (s.map fun e => (eval h e.1).length).sum ≤
          2 ^ (C * (s.length + (s.map fun e => e.1.length + e.2.length).sum) ^ 13) :=
  Qwe.Paper.theorem1 Qwe.Rauzy.Paper.independent

/-- Theorem 2 over any supplied alphabet, including the empty equation.
The second pair of vertices is not required to be satisfiable. -/
theorem graph :
    ∃ C D : Nat, ∀ (A : List Nat) (i : Eqn), AlphabetOn A i → Quadratic i →
      (SatOver A i → ∃ n, n ≤ C * (i.1.length + i.2.length)^15 ∧ Path n i ([],[])) ∧
      (∀ e f : Eqn, Steps i e → Steps e f →
        ∃ n, n ≤ D * (i.1.length + i.2.length)^16 ∧ Path n e f) := by
  obtain ⟨⟨C,acc⟩,D,diam⟩ := Qwe.Paper.theorem2 Qwe.Rauzy.Paper.independent
  exact ⟨C,D,fun A i a q =>
    ⟨fun s => acc i q ((satOver_iff_sat a).mp s),fun _ _ p r => diam q p r⟩⟩

/-- Day and Manea, section 3.1. The two arrows with a twice-occurring head. -/
inductive Arrow : Eqn → Eqn → Prop where
  | left {x : Nat} {y : Sym} {u v : Word} (different : y ≠ .var x)
      (twice : occ x (.var x :: u) + occ x (y :: v) = 2) :
      Arrow (.var x :: u, y :: v) (.var x :: ext x y u, ext x y v)
  | right {x : Nat} {y : Sym} {u v : Word} (different : y ≠ .var x)
      (twice : occ x (y :: u) + occ x (.var x :: v) = 2) :
      Arrow (y :: u, .var x :: v) (ext x y u, .var x :: ext x y v)

theorem arrow_iff (e f : Eqn) : Arrow e f ↔ Step e f ∧ size e = size f := by
  constructor
  · intro a
    cases a with
    | left ne two =>
      refine ⟨.extendL ne,?_⟩
      simp [occ, ne] at two
      simp only [size,List.length_cons,ext_len]
      omega
    | right ne two =>
      refine ⟨.extendR ne,?_⟩
      simp [occ, ne] at two
      simp only [size,List.length_cons,ext_len]
      omega
  · rintro ⟨a,h⟩
    cases a with
    | @eraseL x u v =>
      have := erase_len x u
      have := erase_len x v
      simp only [size,List.length_cons] at h
      omega
    | @eraseR x u v =>
      have := erase_len x u
      have := erase_len x v
      simp only [size,List.length_cons] at h
      omega
    | cancel => simp [size] at h <;> omega
    | extendL ne =>
      apply Arrow.left ne
      simp only [size,List.length_cons,ext_len] at h
      simp [occ,ne]
      omega
    | extendR ne =>
      apply Arrow.right ne
      simp only [size,List.length_cons,ext_len] at h
      simp [occ,ne]
      omega

inductive Trace : Nat → Eqn → Eqn → Prop where
  | nil (e : Eqn) : Trace 0 e e
  | cons {e f g : Eqn} {n : Nat} : Arrow e f → Trace n f g → Trace (n+1) e g

theorem trace_iff (n : Nat) (e f : Eqn) :
    Trace n e f ↔ Rauzy.EqualSteps n e f := by
  constructor
  · intro p
    induction p with
    | nil => exact .nil _
    | cons a _ ih =>
      obtain ⟨b,h⟩ := (arrow_iff _ _).mp a
      exact .cons b h ih
  · intro p
    induction p with
    | nil => exact .nil _
    | cons b h _ ih => exact .cons ((arrow_iff _ _).mpr ⟨b,h⟩) ih

/-- Checking the qv restriction in Day and Manea, Definition 4.1, on
the constant-free permutation pairs used in the manuscript. -/
def twiceIn (i : Nat) (u v : List Nat) :=
  occ i (u.map Sym.var) + occ i (v.map Sym.var) = 2

theorem count_once (i : Nat) (u : List Nat) (nd : u.Nodup) :
    occ i (u.map Sym.var) = if i ∈ u then 1 else 0 := by
  induction u with
  | nil => simp [occ]
  | cons z t ih =>
    obtain ⟨hn,ht⟩ := List.nodup_cons.mp nd
    by_cases e : z = i
    · subst z; simp [occ,ih ht,hn]
    · simp [occ,ih ht,e,Ne.symm e]

def BasicPair (u v : List Nat) : Prop :=
  u.Nodup ∧ u.Perm v ∧
  (∀ i ∈ u ++ v, twiceIn i u v) ∧
  (∀ a b c d, u = a ++ c → v = b ++ d →
    a ≠ [] → b ≠ [] → c ≠ [] → d ≠ [] →
    (∀ i, (i ∈ a ∧ twiceIn i u v) ↔ (i ∈ b ∧ twiceIn i u v)) → False)

theorem basic_iff (e : Eqn) :
    Rauzy.Paper.BasicRegular e ↔ ∃ u v, e = Rauzy.plainEq u v ∧ BasicPair u v := by
  constructor
  · rintro ⟨u,v,rfl,nd,p,ns⟩
    have both : ∀ i ∈ u ++ v, twiceIn i u v := by
      intro i m
      have a : i ∈ u := (List.mem_append.mp m).elim id p.mem_iff.mpr
      have b := p.mem_iff.mp a
      simp [twiceIn,count_once i u nd,count_once i v (p.nodup nd),a,b]
    refine ⟨u,v,rfl,nd,p,both,?_⟩
    intro a b c d hu hv ha hb hc hd h
    apply ns a b c d hu hv ha hb hc hd
    intro i
    constructor
    · intro m
      have l : i ∈ u := hu.symm ▸ List.mem_append_left c m
      exact ((h i).mp ⟨m,both i (List.mem_append_left v l)⟩).1
    · intro m
      have r : i ∈ v := hv.symm ▸ List.mem_append_left d m
      exact ((h i).mpr ⟨m,both i (List.mem_append_right u r)⟩).1
  · rintro ⟨u,v,rfl,nd,p,_,ns⟩
    refine ⟨u,v,rfl,nd,p,?_⟩
    intro a b c d hu hv ha hb hc hd h
    exact ns a b c d hu hv ha hb hc hd (fun i => and_congr (h i) Iff.rfl)

/-- Only the first conclusion of Theorem 8.11 is used. Both endpoints
are concrete ordered pairs of words throughout. -/
theorem diameter_interface {C : Nat}
    (externalBound : ∀ e : Eqn, (∃ u v, e = Rauzy.plainEq u v ∧ BasicPair u v) → 4 ≤ size e →
      ∀ f : Eqn, (∃ n, Trace n e f) → ∃ j ≤ C * size e ^ 10, Trace j e f) :
    Rauzy.Paper.Diameter811 C := by
  rintro e f basic _ len ⟨n,h⟩
  obtain ⟨j,b,t⟩ := externalBound e ((basic_iff e).mp basic) len f ⟨n,(trace_iff n e f).mpr h⟩
  exact ⟨j,b,(trace_iff j e f).mp t⟩

open Qwe.Bit

/-- The language on properly encoded instances, with erasing solutions. -/
theorem problem (k : Nat) (e : Eqn) :
    Language (input k e) ↔
      (2 ≤ k ∧ (∀ c, Sym.con c ∈ e.1 ++ e.2 → c ∈ List.range k) ∧
        (∀ x, occ x e.1 + occ x e.2 ≤ 2)) ∧
      (∃ h : Val, eval h e.1 = eval h e.2 ∧ ∀ x c, c ∈ h x → c ∈ List.range k) :=
  language_input k e

/-- On any two linear sides, retaining variables common to the two
sides coincides with projection to the variables occurring twice. -/
def proj (e : Eqn) (w : Word) := w.filter fun a => match a with
  | .con _ => false
  | .var i => decide (occ i e.1 + occ i e.2 = 2)

theorem proj_common (w v : Word) (a : Ordered.Linear w) (b : Ordered.Linear v) :
    Ordered.common w v = proj (w,v) w := by
  apply List.filter_congr
  intro s m
  cases s with
  | con => rfl
  | var i =>
    have pos : 0 < occ i w := by
      have occ_pos (u : Word) (h : Sym.var i ∈ u) : 0 < occ i u := by
        induction u with
        | nil => simp at h
        | cons z t ih =>
          rcases List.mem_cons.mp h with rfl|hm
          · simp [occ] <;> omega
          · have := ih hm
            simp only [occ]; omega
      exact occ_pos w m
    have := a i
    have := b i
    simp only [decide_eq_decide]
    omega

theorem regular_ordered (u v : Word) :
    Ordered.RegularOrdered (u,v) ↔ Ordered.Linear u ∧ Ordered.Linear v ∧
      proj (u,v) u = proj (u,v) v := by
  have rev : proj (v,u) v = proj (u,v) v := by simp [proj,Nat.add_comm]
  change (Ordered.Linear u ∧ Ordered.Linear v ∧
    Ordered.common u v = Ordered.common v u) ↔ _
  constructor <;> rintro ⟨a,b,h⟩ <;> refine ⟨a,b,?_⟩
  · rwa [←proj_common u v a b,←rev,←proj_common v u b a]
  · rwa [proj_common u v a b,proj_common v u b a,rev]

/-- The extra syntactic requirement of MFCS 2017 in the current encoding. -/
def twoSides (s : Stream) : Bool :=
  match parse s with
  | none => false
  | some (_,u,v) => !u.isEmpty && !v.isEmpty

def nonemptySource (s : Stream) : Prop := twoSides s = true ∧ Ordered.Source s

theorem strict_input (k : Nat) (e : Eqn) :
    nonemptySource (input k e) ↔
      (e.1 ≠ [] ∧ e.2 ≠ []) ∧ Ordered.Instance k e ∧ SatOver (List.range k) e := by
  have code : Ordered.Source (input k e) ↔
      Ordered.Instance k e ∧ SatOver (List.range k) e := by
    constructor
    · rintro ⟨j,f,h,v,s⟩
      have z := (parse_iff _ _ _).mpr h
      rw [(parse_iff _ k e).mpr rfl] at z
      cases z
      exact ⟨v,s⟩
    · rintro ⟨a,b⟩
      exact ⟨k,e,rfl,a,b⟩
  simp [nonemptySource,twoSides,(parse_iff _ k e).mpr rfl,code]

def emptyRight := input 2 ([.var 0],[])

/-- X = epsilon is valid here but outside the 2017 syntax. -/
theorem distinction : Ordered.Source emptyRight ∧ ¬nonemptySource emptyRight := by
  constructor
  · refine ⟨2,([.var 0],[]),rfl,?_,fun _ => [],rfl,?_⟩
    · apply (Ordered.test_iff _ _).mp
      decide
    · simp
  · simp [emptyRight,strict_input]

/-- Front end for the difference between the two syntaxes. -/
def guardSides (s : Stream) : Stream × Nat :=
  (if twoSides s then s else Ordered.no,parseTime s + 1)

theorem guard_correct (s : Stream) :
    nonemptySource s ↔ Ordered.Source (guardSides s).1 := by
  have no : ¬ Ordered.Source Ordered.no := fun h => Ordered.no_false (Ordered.included h)
  cases h : twoSides s <;> simp [nonemptySource,guardSides,h,no]

theorem target_correct (s : Stream) :
    nonemptySource s ↔ Language (Ordered.transduce (guardSides s).1).1 :=
  (guard_correct s).trans (Ordered.correct _)

open Qwe.Bit.Model Qwe.Bit.Model.E

theorem guard_program : Program guardSides := by
  apply E.program <|
    (arg.call parse_program).bind <|
      (((arg.snd.get (zero.pair (nil.pair nil))).snd.fst.op .empty).op .neg).both
        (((arg.snd.get (zero.pair (nil.pair nil))).snd.snd.op .empty).op .neg)
        |>.ite arg.fst (literal Ordered.no)
  intro s
  cases hp : parse s with
  | none =>
    simp [E.op,E.arg,E.fst,E.snd,E.pair,E.call,E.bind,E.ite,E.get,E.zero,E.both,
      E.nil,literal_val,guardSides,twoSides,hp]
  | some p =>
    obtain ⟨k,u,v⟩ := p
    cases u <;> cases v <;>
      simp [E.op,E.arg,E.fst,E.snd,E.pair,E.call,E.bind,E.ite,E.get,E.zero,E.both,
        E.nil,literal_val,guardSides,twoSides,hp]

theorem guard_bounds (s : Stream) :
    (guardSides s).1.length ≤ s.length+16 ∧ (guardSides s).2 ≤ 6*(s.length+8)^3 := by
  have small : Ordered.no.length ≤ 16 := by decide
  have p := Nat.le_trans (parseTime_le s) (parse_cubic (u := s.length+8) (by omega))
  have pos := to_cube (u := s.length+8) (by omega)
  unfold guardSides
  split <;> simp only <;> omega

theorem guard_reduces : Reduces nonemptySource Ordered.Source := by
  refine ⟨_,compile guard_program,guard_correct,6,3,?_⟩
  intro s
  obtain ⟨out,cost⟩ := guard_bounds s
  have pos := to_cube (u := s.length+8) (by omega)
  exact ⟨by omega,cost⟩

def withGuard (f : Stream → Stream × Nat) (s : Stream) :=
  let r := f s
  let q := guardSides r.1
  (q.1,r.2+q.2+1)

theorem withGuard_realizes {f : Stream → Stream × Nat} (a : Realizes f) :
    Realizes (withGuard f) := by
  obtain ⟨p,c,hp⟩ := a
  obtain ⟨q,d,hq⟩ := compile guard_program
  refine ⟨_,.call d (.call c .arg),?_⟩
  intro k x n _ bound
  simp only [withGuard] at bound ⊢
  cases n with
  | zero => omega
  | succ n =>
    obtain ⟨m,h,a⟩ := hp n x n (by omega) (by omega)
    obtain ⟨l,g,b⟩ := hq m (f x).1 m (by omega) (by omega)
    exact ⟨l,by simp only [run,unroll]; simp [run] at h g; simp [h,g],by omega⟩

/-- The source of the existing corollary can be supplied using the
stricter syntax. Both hardness notions here use the SAME model. -/
theorem source_hardness (a : NPHard nonemptySource) : NPHard Ordered.Source := by
  intro L np
  obtain ⟨f,run,correct,C,k,lim⟩ := a L np
  refine ⟨_,withGuard_realizes run,fun s => (correct s).trans (guard_correct _),
    C+17+6*(C+8)^3,k*3,?_⟩
  intro s
  obtain ⟨len,cost⟩ := lim s
  obtain ⟨len',cost'⟩ := guard_bounds (f s).1
  have pos : 0 < (s.length+8)^k := Nat.pow_pos (by omega)
  have big := Nat.pow_le_pow_right (show 0 < s.length+8 by omega) (show k ≤ k*3 by omega)
  have b := Nat.mul_le_mul_left C big
  have t : (f s).1.length + 8 ≤ (C+8)*(s.length+8)^k := by
    rw [Nat.add_mul]; omega
  have u := Nat.mul_le_mul_left 6 (Nat.pow_le_pow_left t 3)
  rw [Nat.mul_pow,←Nat.pow_mul,←Nat.mul_assoc] at u
  simp only [withGuard,Nat.add_mul]
  constructor <;> omega

theorem conditional_result (a : NPHard nonemptySource) : NPComplete Language :=
  Qwe.Paper.verified.2 (source_hardness a)

/-- The manuscript explicitly handles the terminal case of one empty side. -/
theorem empty_case (x : Nat) : Step ([.var x],[]) ([],[]) := by
  have p := Step.eraseL (x := x) (u := []) (v := [])
  exact p

/-- Boundary test for the distinct-head side condition. Extending equal
heads as though they were distinct would allow Xa=X to become a=X.
The actual rules do not permit this and the two satisfiability values differ. -/
theorem same_head_test (x a : Nat) :
    ¬Sat ([.var x,.con a],[.var x]) ∧ Sat ([.con a],[.var x]) ∧
    ¬Step ([.var x,.con a],[.var x]) ([.con a],[.var x]) := by
  have bad : ¬ Sat ([.var x,.con a],[.var x]) := by
    rintro ⟨h,sol⟩
    have n := congrArg List.length sol
    simp [eval,image] at n
  have good : Sat ([.con a],[.var x]) := ⟨fun _ => [a],rfl⟩
  exact ⟨bad,good,fun st => bad (steps_sound (.cons st (.refl _)) good)⟩

#print axioms alphabet_invariance
#print axioms acceptance
#print axioms systems
#print axioms graph
#print axioms arrow_iff
#print axioms trace_iff
#print axioms count_once
#print axioms basic_iff
#print axioms diameter_interface
#print axioms problem
#print axioms proj_common
#print axioms regular_ordered
#print axioms strict_input
#print axioms distinction
#print axioms guard_correct
#print axioms target_correct
#print axioms guard_program
#print axioms guard_bounds
#print axioms guard_reduces
#print axioms withGuard_realizes
#print axioms source_hardness
#print axioms conditional_result
#print axioms empty_case
#print axioms same_head_test

end StatementAudit
