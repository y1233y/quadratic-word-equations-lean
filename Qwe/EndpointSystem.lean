import Qwe.Endpoint

/-! The unsigned system for prescribed endpoints, §3.2.
Variable 0 is W. Variable i + 1 denotes the prefix of variable i
and appears only for those variables which occur exactly twice.
The constants are the tags, independent of the original alphabet. -/
namespace Qwe.Endpoint
namespace Encoding

def active (s : Pair) (i : Nat) : Bool :=
  decide (occ i ((flat s).map Prod.fst) = 2)

theorem active_iff (s : Pair) (i : Nat) : active s i = true ↔ twice s i :=
  decide_eq_true_iff

def code (s : Pair) : Letter → Word
  | (.con _,k) => [.con k]
  | (.var i,k) => if active s i then [.var (i+1),.con k] else [.con k]

def theta (s : Pair) (u : Row) := u.flatMap (code s)
def target (u : Row) : Word := .var 0 :: (u.map (fun a => .con a.2))

def pads (s : Pair) (h : Val) : Pads
  | .con _ => []
  | .var i => if active s i then h (i+1) else []

def assign (p : Pads) (w : List Nat) : Val
  | 0 => w
  | i+1 => p (.var i)

theorem clean (s : Pair) (h : Val) : Clean s (pads s h) := by
  refine ⟨fun _ => rfl,?_⟩
  intro i ne
  apply (active_iff ..).mp
  exact Classical.byContradiction fun no => ne (by simp [pads,no])

theorem recover {p : Pads} {s : Pair} (c : Clean s p) (w : List Nat) :
    pads s (assign p w) = p := by
  funext x
  cases x with
  | con i => exact (c.1 i).symm
  | var i =>
    by_cases b : active s i = true
    · simp [pads,assign,b]
    · have e : p (.var i) = [] := Classical.byContradiction fun ne =>
        b ((active_iff ..).mpr (c.2 i ne))
      simp [pads,b,e]

theorem eval_theta (h : Val) (s : Pair) (u : Row) :
    eval h (theta s u) = expand (pads s h) u := by
  induction u with
  | nil => rfl
  | cons a u ih =>
    change eval h (code s a ++ theta s u) = (pads s h a.1 ++ [a.2]) ++ expand (pads s h) u
    rw [eval,List.flatMap_append,←eval,←eval,ih]
    rcases a with ⟨(_|_),_⟩
    · simp only [code,pads]; split <;> rfl
    · rfl

theorem eval_target (h : Val) (u : Row) :
    eval h (target u) = h 0 ++ u.map Prod.snd := by
  simp [target,eval,image,List.flatMap_map]
  induction u <;> simp [*]

theorem theta_length (s : Pair) (u : Row) : (theta s u).length ≤ 2 * u.length := by
  induction u with
  | nil => simp [theta]
  | cons x u ih =>
    have le : (code s x).length ≤ 2 := by
      rcases x with ⟨(_|_),_⟩
      · simp only [code]; split <;> simp
      · exact Nat.le_succ _
    change (code s x ++ theta s u).length ≤ _
    rw [List.length_append,List.length_cons]
    omega

theorem target_length (u : Row) : (target u).length = u.length+1 := by simp [target]

theorem theta_zero (s : Pair) (u : Row) : occ 0 (theta s u) = 0 := by
  induction u with
  | nil => rfl
  | cons x u ih =>
    change occ _ (code s x ++ theta s u) = _
    rw [occ_append,ih]
    rcases x with ⟨(_|_),_⟩
    · simp only [code]; split <;> simp [occ]
    · simp [code,occ]

theorem theta_succ (s : Pair) (i : Nat) (u : Row) :
    occ (i+1) (theta s u) =
      if active s i then occ i (u.map Prod.fst) else 0 := by
  induction u with
  | nil => simp [theta,occ]
  | cons x u ih =>
    change occ _ (code s x ++ theta s u) = _
    rw [occ_append,ih]
    rcases x with ⟨j|k,n⟩
    · by_cases e : j = i
      · subst j; cases h : active s i <;> simp [code,h,occ]
      · cases h : active s j <;> simp [code,h,occ,e]
    · simp [code,occ]

theorem occ_target (i : Nat) (u : Row) : occ i (target u) = if i = 0 then 1 else 0 := by
  have h : occ i (u.map (fun a => .con a.2)) = 0 := by
    induction u <;> simp [occ, *]
  simp [target,occ,h,eq_comm]

end Encoding

open Encoding

def system (s t : Pair) : System :=
  [(theta s s.1,target t.1),(theta s s.2,target t.2)]

theorem system_solves {h : Val} {s t : Pair} :
    sysSolves h (system s t) ↔ Holds s t (pads s h) (h 0) := by
  simp [sysSolves,system,Solves,Holds,clean,eval_theta,eval_target]

theorem system_iff {s t : Pair} :
    (∃ h, sysSolves h (system s t)) ↔ ∃ p w, Holds s t p w := by
  constructor
  · rintro ⟨h,eq⟩
    exact ⟨_,_,system_solves.mp eq⟩
  · rintro ⟨p,w,h⟩
    refine ⟨assign p w,system_solves.mpr ?_⟩
    rw [recover h.1]
    exact h

theorem system_quad (s t : Pair) : sysQuad (system s t) := by
  intro i
  cases i with
  | zero => simp [system,sysOcc,theta_zero,occ_target]
  | succ i =>
    simp only [system,sysOcc,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
      theta_succ,occ_target]
    by_cases h : active s i = true
    · have e := (active_iff ..).mp h
      simp [twice,flat] at e
      simp [h,e]
    · simp [h]

theorem system_size {s t : Pair} (perm : (flat s).Perm (flat t)) :
    sysSize (system s t) ≤ 3 * size (erase s) + 4 := by
  have b := theta_length s s.1
  have c := theta_length s s.2
  have e := perm.length_eq
  simp [flat] at e
  simp [sysSize,system,size,erase,target_length]
  omega

theorem system_size_le {s t : Pair} (perm : (flat s).Perm (flat t))
    (pos : 0 < size (erase s)) : sysSize (system s t) ≤ 7 * size (erase s) := by
  have := system_size perm
  omega


theorem pad_length {s t : Pair} (h : Val) (x : Sym) :
    (pads s h x).length ≤ common h (system s t) := by
  cases x with
  | con _ => exact Nat.zero_le _
  | var i =>
    by_cases a : active s i = true
    · have e := (active_iff ..).mp a
      simp [twice,flat] at e
      have pos : 0 < occ (i+1) (theta s s.1 ++ theta s s.2) := by
        simp [theta_succ,a,e]
      have cap := image_le_eval h (i+1) _ pos
      simp only [eval,List.flatMap_append,List.length_append] at cap
      simpa [pads,a,system,common,eval] using cap
    · simp [pads,a]

theorem word_length {s t : Pair} {h : Val} (sol : sysSolves h (system s t)) :
    (h 0).length ≤ common h (system s t) := by
  have e := (system_solves.mp sol).2.1
  simp [system,common,eval_theta,e]
  omega

theorem shrink {s t : Pair} {C : Nat} (short : SystemBound C 13)
    (perm : (flat s).Perm (flat t)) (pos : 0 < size (erase s))
    (sat : ∃ p w, Holds s t p w) :
    ∃ p w, Holds s t p w ∧ ∀ a, wt p a < 2 ^ ((C * 7^13 + 2) * size (erase s)^13) := by
  obtain ⟨h,sol,cap⟩ := short _ (system_quad s t) (system_iff.mpr sat)
  refine ⟨_,_,system_solves.mp sol,fun a => ?_⟩
  have b := Nat.le_trans (pad_length h a) cap
  have e := Nat.mul_le_mul_left C (Nat.pow_le_pow_left (system_size_le perm pos) 13)
  rw [Nat.mul_pow,←Nat.mul_assoc] at e
  have p := Nat.pow_pos (n := 13) pos
  have grow : C * sysSize (system s t)^13 + 1 + 1 ≤ (C * 7^13 + 2) * size (erase s)^13 := by
    rw [Nat.add_mul]; omega
  apply Nat.lt_of_lt_of_le _ (Nat.pow_le_pow_right (by decide : 0 < 2) grow)
  rw [Nat.pow_succ,Nat.pow_succ]
  have z := Nat.pow_pos (n := C * sysSize (system s t)^13) (by decide : 0 < 2)
  unfold wt
  omega

end Qwe.Endpoint
