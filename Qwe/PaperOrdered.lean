import Qwe.BitLimit

/-!
Corollary 3, lower bound. Day–Manea–Nowotka, Theorem 4, concerns
regular-ordered inputs. Their inclusion is the identity on instances.
For a reduction between *total languages* we also send malformed or
out-of-class strings to a fixed no-instance. The cost model is the one
in BitScan. There is no dependency on X3C.
-/
namespace Qwe.Bit.Ordered

def Linear (w : Word) := ∀ i, occ i w ≤ 1

/-- Read the variables present on both sides, in the order on this side. -/
def common (w v : Word) := w.filter fun a => match a with
  | .var i => decide (0 < occ i v)
  | .con _ => false

def RegularOrdered (e : Eqn) : Prop :=
  Linear e.1 ∧ Linear e.2 ∧ common e.1 e.2 = common e.2 e.1

theorem quadratic {e : Eqn} (h : RegularOrdered e) : Quadratic e :=
  fun i => Nat.add_le_add (h.1 i) (h.2.1 i)

def Instance (k : Nat) (e : Eqn) :=
  2 ≤ k ∧ AlphabetOn (List.range k) e ∧ RegularOrdered e

def Source (s : Stream) :=
  ∃ k e, s = input k e ∧ Instance k e ∧ SatOver (List.range k) e

theorem valid {k : Nat} {e : Eqn} (h : Instance k e) : ValidInput k e :=
  ⟨h.1,h.2.1,quadratic h.2.2⟩

theorem included {s : Stream} (h : Source s) : Language s := by
  obtain ⟨k,e,p,a,b⟩ := h
  exact ⟨k,e,p,valid a,b⟩

/-- On the input domain of the cited problem the certificate and the
equation itself can be left unchanged. -/
theorem identity_on_instances {k : Nat} {e : Eqn} (h : Instance k e) :
    Language (input k e) ↔ SatOver (List.range k) e := by
  rw [language_input, and_iff_right (valid h)]

/-- First count occurrences in the full side w, then in the opposite
side v. A comparison with zero or one looks at at most two constructors. -/
def scan (w v : Word) : Word → (Bool × Word) × Nat
  | [] => ((true,[]),1)
  | .con _ :: xs =>
    let r := scan w v xs
    (r.1,r.2+1)
  | .var i :: xs =>
    let r := scan w v xs
    let a := count i w
    let b := count i v
    ((decide (a.1 ≤ 1) && r.1.1,if 0 < b.1 then .var i :: r.1.2 else r.1.2),
      r.2+a.2+b.2+3)

theorem scan_spec (w v xs : Word) :
    ((scan w v xs).1.1 = true ↔ ∀ i, Sym.var i ∈ xs → occ i w ≤ 1) ∧
    (scan w v xs).1.2 = common xs v := by
  induction xs with
  | nil => simp [scan,common]
  | cons a xs ih =>
    cases a with
    | con => simpa [scan,common] using ih
    | var j =>
      simp only [scan,Bool.and_eq_true,decide_eq_true_eq,(count_spec _ _).1,ih.1,ih.2,
        List.mem_cons,Sym.var.injEq]
      constructor
      · constructor
        · rintro ⟨first,rest⟩ i (rfl|mem)
          · exact first
          · exact rest i mem
        · intro h
          exact ⟨h j (.inl rfl),fun i m => h i (.inr m)⟩
      · simp [common,List.filter_cons]

theorem own (w v : Word) : (scan w v w).1.1 = true ↔ Linear w := by
  rw [(scan_spec _ _ _).1]
  refine ⟨fun ok i => ?_,fun h i _ => h i⟩
  by_cases m : Sym.var i ∈ w
  · exact ok i m
  have zero : ∀ u : Word, Sym.var i ∉ u → occ i u = 0 := by
    intro u hu
    induction u with
    | nil => rfl
    | cons a t ih =>
      simp only [List.mem_cons,not_or] at hu
      simp [occ,Ne.symm hu.1,ih hu.2]
  rw [zero w m]; decide

def compareWords : Word → Word → Bool × Nat
  | [],[] => (true,1)
  | a::u,b::v =>
    let p := eqSym a b
    let q := compareWords u v
    (p.1 && q.1,p.2+q.2+1)
  | _,_ => (false,1)

theorem compare_spec (u v : Word) : (compareWords u v).1 = true ↔ u = v := by
  induction u generalizing v with
  | nil => cases v <;> simp [compareWords]
  | cons a u ih =>
    cases v <;> simp [compareWords, (eqSym_spec _ _).1,ih]

def inspectOrdered (k : Nat) (e : Eqn) : Bool × Nat :=
  let r := inspect k e
  let a := scan e.1 e.2 e.1
  let b := scan e.2 e.1 e.2
  let c := compareWords a.1.2 b.1.2
  (r.1 && a.1.1 && b.1.1 && c.1,r.2+a.2+b.2+c.2+4)

theorem test_iff (k : Nat) (e : Eqn) :
    (inspectOrdered k e).1 = true ↔ Instance k e := by
  simp only [inspectOrdered,Bool.and_eq_true,inspect_iff,own,compare_spec,(scan_spec _ _ _).2]
  exact ⟨fun ⟨⟨⟨v,l⟩,r⟩,e⟩ => ⟨v.1,v.2.1,l,r,e⟩,
    fun h => ⟨⟨⟨valid h,h.2.2.1⟩,h.2.2.2.1⟩,h.2.2.2.2⟩⟩

def no := input 2 ([.con 0],[.con 1])
theorem no_false : ¬Language no := by
  rw [no,language_input]
  rintro ⟨_,h,sol,_⟩
  simp [Solves,eval,image] at sol

def transduce (s : Stream) : Stream × Nat :=
  match parse s with
  | none => (no,parseTime s+16)
  | some (k,e) =>
    let r := inspectOrdered k e
    (if r.1 then s else no,parseTime s+r.2+16)

theorem unchanged {k : Nat} {e : Eqn} (a : Instance k e) :
    (transduce (input k e)).1 = input k e := by
  simp only [transduce,(parse_iff _ k e).mpr rfl,(test_iff k e).mpr a,ite_true]

theorem correct (s : Stream) : Source s ↔ Language (transduce s).1 := by
  constructor
  · rintro ⟨k,e,rfl,h,t⟩
    rwa [unchanged h,identity_on_instances h]
  intro ok
  unfold transduce at ok
  cases h : parse s with
  | none => rw [h] at ok; exact False.elim (no_false ok)
  | some p =>
    obtain ⟨k,e⟩ := p
    rw [h] at ok
    by_cases a : Instance k e
    · have code := (parse_iff _ _ _).mp h
      simp only [(test_iff k e).mpr a,ite_true] at ok
      exact ⟨k,e,code,a,(identity_on_instances a).mp (code ▸ ok)⟩
    · have bad := Bool.eq_false_iff.mpr (fun h => a ((test_iff _ _).mp h))
      simp only [bad,Bool.false_eq_true,ite_false] at ok
      exact False.elim (no_false ok)

end Qwe.Bit.Ordered
