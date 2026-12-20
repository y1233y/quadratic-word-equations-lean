import Qwe.HardChoice

/-! # Exact cover by 3-sets (X3C)

There are n vertices numbered 0,...,n-1. A triple has three distinct
vertices. Its list position, starting at zero, is its set identifier.
The universe is explicit. Thus n is bounded by the input length.
The reduction does not assume that every vertex occurs in the input. -/
namespace Qwe.Hard
open Sym

structure Triple where
  a : Nat
  b : Nat
  c : Nat
  ab : a ≠ b
  ac : a ≠ c
  bc : b ≠ c
  deriving Repr

def Bounded (n : Nat) (ts : List Triple) :=
  ∀ t ∈ ts, t.a < n ∧ t.b < n ∧ t.c < n

def covers (t : Triple) (x : Nat) := x == t.a || x == t.b || x == t.c

def degree (sel : Nat → Bool) (x : Nat) : Nat → List Triple → Nat
  | _, [] => 0
  | i, t :: ts => (if sel i && covers t x then 1 else 0) + degree sel x (i+1) ts

def ExactCover (n : Nat) (ts : List Triple) :=
  ∃ sel : Nat → Bool, ∀ x < n, degree sel x 0 ts = 1

/-- A vertex contributes at most one slot from each triple. -/
def incident (x i : Nat) (t : Triple) : Word :=
  if x = t.a then [var (5*i)]
  else if x = t.b then [var (5*i+1)]
  else if x = t.c then [var (5*i+2)]
  else []

def column (x : Nat) : Nat → List Triple → Word
  | _, [] => []
  | i, t :: ts => incident x i t ++ column x (i+1) ts

def checkVertex (ts : List Triple) (x : Nat) : Test := ⟨column x 0 ts, [1]⟩

def tests (n : Nat) (ts : List Triple) : List Test :=
  (List.range ts.length).map pick ++ (List.range n).map (checkVertex ts)

def equation (n : Nat) (ts : List Triple) := pack (tests n ts)

variable {n i x : Nat} {ts : List Triple} {h : Val}

private theorem lift_single {w : Word} {j : Nat} (hit : var j ∈ w) (eq : eval h w = [1]) :
    single (h j) := by
  obtain ⟨a,b,rfl⟩ := List.append_of_mem hit
  have t : eval h a ++ (h j ++ eval h b) = [1] := by
    rw [ev_app] at eq
    exact eq
  cases e : h j with
  | nil => exact ⟨false,rfl⟩
  | cons k ks =>
    rw [e,List.cons_append] at t
    cases g : eval h a with
    | nil =>
      rw [g,List.nil_append] at t
      obtain ⟨rfl,p⟩ := List.cons.inj t
      have empty := (List.append_eq_nil_iff.mp p).1
      subst ks
      exact ⟨true,rfl⟩
    | cons x xs =>
      rw [g,List.cons_append] at t
      simp at t

/-- The recorded choice is read once, at the first slot. -/
def decode (h : Val) (i : Nat) := decide (h (5*i) = [1])

def Coherent (h : Val) (f : Nat → Bool) (i m : Nat) :=
  ∀ j, i ≤ j → j < i+m →
    h (5*j) = bit (f j) ∧ h (5*j+1) = bit (f j) ∧ h (5*j+2) = bit (f j)

theorem encoded (g : Nat → Bool) (m : Nat) : Coherent (encode g) g 0 m := by
  intro j _ _
  exact ⟨encode_slot g j 0 (by decide),encode_slot g j 1 (by decide),
    encode_slot g j 2 (by decide)⟩

private theorem read_all (valid : Bounded n ts)
    (choices : ∀ j, i ≤ j → j < i+ts.length → Meets h (pick j))
    (bits : ∀ x < n, ∀ j, var j ∈ column x i ts → single (h j)) :
    Coherent h (decode h) i ts.length := by
  induction ts generalizing i with
  | nil =>
    intro _ _ _
    simp at *
    omega
  | cons t ts ih =>
    have vt := valid t List.mem_cons_self
    have rest : Bounded n ts := fun _ m => valid _ (List.mem_cons_of_mem _ m)
    have hit : ∀ x < n, ∀ j, var j ∈ incident x i t → single (h j) :=
      fun x lt j m => bits x lt j (List.mem_append_left _ m)
    have left := hit t.a vt.1 (5*i) (by simp [incident])
    have middle := hit t.b vt.2.1 (5*i+1) (by simp [incident,t.ab.symm])
    have right := hit t.c vt.2.2 (5*i+2) (by simp [incident,t.ac.symm,t.bc.symm])
    simp only [List.length_cons] at choices ⊢
    intro j lo hi
    rcases Nat.eq_or_lt_of_le lo with eq|lt
    · subst j
      obtain ⟨b,l,m,r⟩ := pick_sound (choices _ (Nat.le_refl _) (by omega)) left middle right
      have id : decode h i = b := by cases b <;> simp [decode,l,bit]
      rw [id]
      exact ⟨l,m,r⟩
    · exact ih (i := i+1) rest (fun _ _ _ => choices _ (by omega) (by omega))
        (fun x h j m => bits x h j (List.mem_append_right _ m)) j (by omega) (by omega)

private theorem ev_slot {f : Nat → Bool} (t : Triple)
    (agree : h (5*i) = bit (f i) ∧ h (5*i+1) = bit (f i) ∧ h (5*i+2) = bit (f i)) :
    eval h (incident x i t) = List.replicate (if f i && covers t x then 1 else 0) 1 := by
  unfold incident
  split
  · next a => cases e : f i <;> simp [eval,image,agree.1,bit,covers,a,e]
  split
  · next b => cases e : f i <;> simp [eval,image,agree.2.1,bit,covers,b,e]
  split
  · next c => cases e : f i <;> simp [eval,image,agree.2.2,bit,covers,c,e]
  next a b c => simp [eval,covers,a,b,c]

theorem ev_column {f : Nat → Bool} (x : Nat) (agree : Coherent h f i ts.length) :
    eval h (column x i ts) = List.replicate (degree f x i ts) 1 := by
  induction ts generalizing i with
  | nil => rfl
  | cons t ts ih =>
    simp only [List.length_cons] at agree
    rw [column,ev_app,ev_slot t (agree _ (Nat.le_refl i) (by omega)),
      ih (fun j _ _ => agree j (by omega) (by omega)),degree,List.replicate_append_replicate]

theorem vertex_iff {f : Nat → Bool} (a : Coherent h f 0 ts.length) :
    Meets h (checkVertex ts x) ↔ degree f x 0 ts = 1 := by
  change eval h (column x 0 ts) = [1] ↔ _
  rw [ev_column x a]
  refine ⟨fun e => ?_, fun e => by rw [e]; rfl⟩
  simpa using congrArg List.length e

theorem equation_iff (n : Nat) (ts : List Triple) (h : Val) :
    Solves h (equation n ts) ↔ (∀ j < ts.length, Meets h (pick j)) ∧
      (∀ x < n, Meets h (checkVertex ts x)) := by
  have clean : ∀ t ∈ tests n ts, score t.text = 0 := by
    simp only [tests,List.mem_append,List.mem_map,List.mem_range]
    rintro _ (⟨i,_,rfl⟩|⟨x,_,rfl⟩)
    · exact pick_clean _
    · rfl
  rw [equation,pack_solves h clean]
  simp [tests]
  grind

theorem sat_iff (v : Bounded n ts) : Sat (equation n ts) ↔ ExactCover n ts := by
  constructor
  · rintro ⟨h,hs⟩
    obtain ⟨a,b⟩ := (equation_iff n ts h).mp hs
    have agree := read_all (i := 0) (h := h) v (fun j _ lt => a j (by omega))
      (fun x lt _ m => lift_single m (b x lt))
    exact ⟨decode h, fun x lt => (vertex_iff agree).mp (b x lt)⟩
  · rintro ⟨f,hf⟩
    exact ⟨encode f,(equation_iff _ _ _).mpr ⟨fun i _ => pick_complete f i,
      fun x lt => (vertex_iff (encoded f ts.length)).mpr (hf x lt)⟩⟩

end Qwe.Hard
