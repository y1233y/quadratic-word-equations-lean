import Qwe.Semantics

/-! # Packing many binary tests into one equation
A delimiter 01110 between tests contains one copy of 111. Counting even
overlapping copies forces all delimiters to align. No prior restriction
is placed on valuations, including empty images of variables. -/
namespace Qwe.Hard

abbrev Bits := List Nat

def sep : Bits := [0,1,1,1,0]

def hit (x : Nat) (xs : Bits) : Bool := x == 1 && xs.take 2 == [1,1]

def score : Bits → Nat
  | [] => 0
  | x :: xs => (if hit x xs then 1 else 0) + score xs

def first : Bits → Bits
  | [] => []
  | x :: xs => if hit x xs then [] else x :: first xs

private theorem hit_sep (x : Nat) (s t : Bits) :
    hit x (s ++ sep ++ t) = hit x s := by
  match s with
  | [] | [_] | _::_::_ => simp [hit,sep]

theorem score_sep (s t : Bits) :
    score (s ++ sep ++ t) = score s + 1 + score t := by
  induction s with
  | nil =>
    cases t with
    | nil => decide
    | cons x xs => simp [sep,score,hit]
  | cons x s ih =>
    simp only [List.cons_append, score, hit_sep, ih]
    omega

theorem first_sep (s t : Bits) (clean : score s = 0) :
    first (s ++ sep ++ t) = s ++ [0] := by
  induction s with
  | nil => rfl
  | cons x s ih =>
    rw [score] at clean
    have no : hit x s = false := by
      cases eq : hit x s <;> simp_all
    have h : score s = 0 := by simpa [no] using clean
    simp only [List.cons_append,first,hit_sep,no,ih h]
    simp

def together (ws : List Bits) : Bits := ws.flatMap (· ++ sep)

private theorem lower (ws : List Bits) : ws.length ≤ score (together ws) := by
  induction ws with
  | nil => exact Nat.zero_le _
  | cons w ws ih =>
    change ws.length + 1 ≤ score (w ++ sep ++ together ws)
    rw [score_sep]
    omega

private theorem exact_score (ws : List Bits) (clean : ∀ w ∈ ws, score w = 0) :
    score (together ws) = ws.length := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    change score (w ++ sep ++ together ws) = ws.length + 1
    rw [score_sep, clean w List.mem_cons_self, ih (by exact fun _ m => clean _ (by simp [m]))]
    omega

theorem align {xs ys : List Bits} (lengths : xs.length = ys.length)
    (clean : ∀ w ∈ ys, score w = 0) (eq : together xs = together ys) : xs = ys := by
  induction ys generalizing xs with
  | nil => simpa using lengths
  | cons y ys ih =>
    cases xs with
    | nil => simp at lengths
    | cons x xs =>
      have lo := lower xs
      have hi := exact_score (y :: ys) clean
      rw [← eq] at hi
      change score (x ++ sep ++ together xs) = ys.length + 1 at hi
      rw [score_sep] at hi
      simp only [List.length_cons] at lengths
      have hx : score x = 0 := by omega
      have h := congrArg first eq
      change first (x ++ sep ++ together xs) = first (y ++ sep ++ together ys) at h
      rw [first_sep _ _ hx, first_sep _ _ (clean _ List.mem_cons_self)] at h
      have ex := List.append_cancel_right h
      subst x
      change y ++ sep ++ together xs = y ++ sep ++ together ys at eq
      rw [ih (Nat.succ.inj lengths) (fun _ m => clean _ (by simp [m]))
        (List.append_cancel_left eq)]

structure Test where
  pat : Word
  text : Bits
  deriving Repr

def left (t : Test) := t.pat ++ sep.map Sym.con

def pack (ts : List Test) : Eqn :=
  (ts.flatMap left, (together (ts.map Test.text)).map Sym.con)

def Meets (h : Val) (t : Test) := eval h t.pat = t.text

theorem ev_app (h : Val) (u v : Word) : eval h (u ++ v) = eval h u ++ eval h v :=
  List.flatMap_append

theorem ev_text (h : Val) (s : Bits) : eval h (s.map Sym.con) = s := by
  induction s <;> simp_all [eval,image]

private theorem ev_left (h : Val) (ts : List Test) :
    eval h (ts.flatMap left) = together (ts.map (fun t => eval h t.pat)) := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    rw [List.flatMap_cons,ev_app,ih,left,ev_app,ev_text]
    rfl

theorem pack_solves (h : Val) {ts : List Test} (clean : ∀ t ∈ ts, score t.text = 0) :
    Solves h (pack ts) ↔ ∀ t ∈ ts, Meets h t := by
  unfold Solves pack
  simp only [ev_left,ev_text]
  have ok : ∀ w ∈ ts.map Test.text, score w = 0 := by
    intro w m
    obtain ⟨t,mem,rfl⟩ := List.mem_map.mp m
    exact clean _ mem
  constructor
  · intro eq
    have same := align (by simp) ok eq
    exact List.map_eq_map_iff.mp same
  · intro eq
    exact congrArg together (List.map_eq_map_iff.mpr eq)

theorem no_var_text (x : Nat) (s : Bits) : occ x (s.map Sym.con) = 0 := by
  induction s <;> simp_all [occ]

theorem occ_pack (x : Nat) (ts : List Test) :
    occ x (pack ts).1 + occ x (pack ts).2 = occ x (ts.flatMap Test.pat) := by
  simp only [pack,no_var_text,Nat.add_zero]
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    simp only [List.flatMap_cons,occ_append,ih]
    simp [left,no_var_text]

def Binary (t : Test) :=
  (∀ c, Sym.con c ∈ t.pat → c ∈ [0,1]) ∧ (∀ c ∈ t.text, c ∈ [0,1])

theorem pack_alphabet {ts : List Test} (ok : ∀ t ∈ ts, Binary t) :
    AlphabetOn [0,1] (pack ts) := by
  intro c m
  have sepOk : ∀ c ∈ sep, c ∈ [0,1] := by simp [sep]
  rcases List.mem_append.mp m with pat|txt
  · obtain ⟨t,mem,inside⟩ := List.mem_flatMap.mp pat
    rcases List.mem_append.mp inside with hit|stop
    · exact (ok _ mem).1 _ hit
    obtain ⟨x,m,e⟩ := List.mem_map.mp stop
    cases e
    exact sepOk _ m
  · obtain ⟨x,mem,e⟩ := List.mem_map.mp txt
    cases e
    obtain ⟨b,hit,inside⟩ := List.mem_flatMap.mp mem
    obtain ⟨t,h,rfl⟩ := List.mem_map.mp hit
    exact (List.mem_append.mp inside).elim ((ok _ h).2 _) (sepOk _)

end Qwe.Hard
