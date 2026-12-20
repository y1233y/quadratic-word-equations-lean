import Qwe.HardSize

/-! # X3C on bit strings
The source format uses the same prefix syntax as the verifier. It stores
the universe size followed by a list of triples of vertex identifiers.
Each identifier has the token prefix 10. Two final zero bits denote the
end of the list. Invalid encodings receive a fixed negative answer.
-/
namespace Qwe.Hard
open Bit

def vertices (t : Triple) : Word := [.con t.a,.con t.b,.con t.c]

def source (n : Nat) (ts : List Triple) := input n (ts.flatMap vertices,[])

def X3C (s : Stream) :=
  ∃ n ts, s = source n ts ∧ Bounded n ts ∧ ExactCover n ts

/-- All six comparisons descend the unary inputs explicitly. -/
def testTriple (n a b c : Nat) : Option Triple × Nat :=
  let p := cmp a b
  let q := cmp a c
  let r := cmp b c
  let u := cmp a n
  let v := cmp b n
  let w := cmp c n
  let time := p.2+q.2+r.2+u.2+v.2+w.2+1
  if h : p.1 ≠ .eq ∧ q.1 ≠ .eq ∧ r.1 ≠ .eq ∧ u.1 = .lt ∧ v.1 = .lt ∧ w.1 = .lt then
    (some ⟨a,b,c,mt (cmp_spec a b).1.mpr h.1,mt (cmp_spec a c).1.mpr h.2.1,
      mt (cmp_spec b c).1.mpr h.2.2.1⟩,time)
  else (none,time)

theorem triple_iff (n a b c : Nat) (t : Triple) :
    (testTriple n a b c).1 = some t ↔
    a = t.a ∧ b = t.b ∧ c = t.c ∧ a < n ∧ b < n ∧ c < n := by
  obtain ⟨x,y,z,xy,xz,yz⟩ := t
  unfold testTriple
  dsimp only
  split
  · next h =>
      have lim := h.2.2.2
      simp [(cmp_spec _ _).2.1] at lim
      simp
      grind
  · simp_all [(cmp_spec _ _).1,(cmp_spec _ _).2.1]
    grind

def readSet (n : Nat) : Word → Option (List Triple) × Nat
  | [] => (some [],1)
  | .con a :: .con b :: .con c :: xs =>
    let p := testTriple n a b c
    let r := readSet n xs
    (match p.1,r.1 with
      | some t,some ts => some (t::ts)
      | _,_ => none,1+p.2+r.2)
  | _ => (none,1)

theorem set_sound {n : Nat} {w : Word} {ts : List Triple}
    (p : (readSet n w).1 = some ts) : w = ts.flatMap vertices ∧ Bounded n ts := by
  induction w using readSet.induct n generalizing ts with
  | case1 =>
    cases p
    exact ⟨rfl,by simp [Bounded]⟩
  | case2 a b c xs ih =>
    simp only [readSet] at p
    split at p
    next t u h k =>
      cases p
      have k' := ih k
      obtain ⟨rfl,rfl,rfl,v⟩ := (triple_iff _ _ _ _ _).mp h
      rw [k'.1]
      exact ⟨rfl,fun y m => (List.mem_cons.mp m).elim (fun eq => eq.symm ▸ v)
        (fun hit => k'.2 y hit)⟩
    · contradiction
  | case3 => simp_all [readSet]

theorem set_ok {n : Nat} {ts : List Triple} (h : Bounded n ts) :
    (readSet n (ts.flatMap vertices)).1 = some ts := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    have u := (triple_iff n t.a t.b t.c t).mpr ⟨rfl,rfl,rfl,h _ List.mem_cons_self⟩
    have v := ih (fun y m => h _ (List.mem_cons_of_mem _ m))
    simp only [List.flatMap_cons,vertices,List.cons_append,List.nil_append,readSet,u,v]

theorem set_time (n N : Nat) (w : Word) (width : ∀ x ∈ w, ident x ≤ N) :
    (readSet n w).2 ≤ w.length*(6*N+8)+1 := by
  induction w using readSet.induct n with
  | case1 => simp [readSet]
  | case2 a b c xs ih =>
    specialize ih (fun x m => width _ (by simp [m]))
    have aa : a ≤ N := width (.con a) (by simp)
    have bb : b ≤ N := width (.con b) (by simp)
    have cc : c ≤ N := width (.con c) (by simp)
    have p := (cmp_spec a b).2.2
    have q := (cmp_spec a c).2.2
    have r := (cmp_spec b c).2.2
    have u := (cmp_spec a n).2.2
    have v := (cmp_spec b n).2.2
    have w := (cmp_spec c n).2.2
    simp only [readSet,testTriple,List.length_cons,Nat.succ_mul]
    simp only [Nat.succ_mul] at ih
    split <;> omega
  | case3 => simp_all [readSet]

def decodeX (s : Stream) : Option (Nat × List Triple) × Nat :=
  match parse s with
  | some (n,w,[]) =>
    let p := readSet n w
    (p.1.map (n,·),parseTime s + 1 + p.2)
  | _ => (none,parseTime s + 1)

theorem decode_iff (s : Stream) (n : Nat) (ts : List Triple) :
    (decodeX s).1 = some (n,ts) ↔ s = source n ts ∧ Bounded n ts := by
  constructor
  · unfold decodeX
    split
    next k w e =>
      simp only [Option.map_eq_some_iff,Prod.mk.injEq]
      rintro ⟨u,h,rfl,rfl⟩
      have z := set_sound h
      rw [(parse_iff _ _ _).mp e,z.1]
      exact ⟨rfl,z.2⟩
    · simp
  · rintro ⟨rfl,h⟩
    simp [decodeX,source,(parse_iff _ _ _).mpr rfl,set_ok h]

def decodeLimit (N : Nat) := parseLimit N + 1 + (N*(6*N+8)+1)

theorem decode_time (s : Stream) : (decodeX s).2 ≤ decodeLimit s.length := by
  have b := parseTime_le s
  unfold decodeX decodeLimit
  split
  next k w e =>
    have lim := input_bound k (w,[])
    rw [←(parse_iff _ _ _).mp e] at lim
    have le : w.length ≤ s.length := by
      simp [size] at lim
      omega
    have h := set_time k s.length w (fun x m => lim.2 _ (List.mem_append_left _ m))
    have l := Nat.mul_le_mul_right (6*s.length+8) le
    dsimp only
    omega
  · dsimp only
    omega

theorem source_lower (n : Nat) (ts : List Triple) :
    n + 3*ts.length + 3 ≤ (source n ts).length := by
  have size_eq : (ts.flatMap vertices).length = 3*ts.length := by
    induction ts with
    | nil => rfl
    | cons t ts ih =>
      rw [List.flatMap_cons,List.length_append,ih,List.length_cons,Nat.mul_succ]
      simp [vertices,Nat.add_comm]
  simpa [source,size,size_eq] using (input_bound n (ts.flatMap vertices,[])).1

theorem source_upper {n : Nat} {ts : List Triple} (h : Bounded n ts) :
    (source n ts).length ≤ 3*ts.length*(n+3)+n+3 := by
  have width : Width n (ts.flatMap vertices,[]) := by
    simp only [Width,List.append_nil,List.mem_flatMap]
    rintro x ⟨t,m,u⟩
    have p := h _ m
    simp only [vertices,List.mem_cons,List.not_mem_nil,or_false] at u
    rcases u with rfl|rfl|rfl <;> simp only [ident] <;> omega
  have len : (ts.flatMap vertices).length = 3*ts.length := by
    clear width
    induction ts with
    | nil => rfl
    | cons t ts ih =>
      rw [List.flatMap_cons,List.length_append,ih (fun _ m => h _ (List.mem_cons_of_mem _ m)),
        List.length_cons,Nat.mul_succ]
      simp [vertices,Nat.add_comm]
  simpa [source,size,len] using input_upper n width

end Qwe.Hard
