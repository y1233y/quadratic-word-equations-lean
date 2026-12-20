import Qwe.BitScan

/-! # Unary identifier costs along the path
Each substitution scan is explicit. The replacement list has length
zero or two in a command. No identifier is copied by value.
-/
namespace Qwe.Bit

def replace (i : Nat) (t : Word) : Word → Word × Nat
  | [] => ([],1)
  | a::w =>
    let r := replace i t w
    let s := eqSym a (.var i)
    (if s.1 then t ++ r.1 else a::r.1, r.2+s.2+1)

theorem replace_eq (i : Nat) (t w : Word) :
    (replace i t w).1 = subst i t w := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    simp [replace,(eqSym_spec _ _).1,ih,subst]
    split <;> simp

theorem replace_bound (i : Nat) (t w : Word) (N : Nat)
    (width : ∀ x ∈ w, ident x ≤ N) :
    (replace i t w).2 ≤ w.length*(N+3)+1 := by
  induction w with
  | nil => simp [replace]
  | cons a w ih =>
    specialize ih (fun x m => width x (List.mem_cons_of_mem _ m))
    have lim := width _ List.mem_cons_self
    have := (eqSym_spec a (.var i)).2
    simp only [replace,List.length_cons,Nat.succ_mul]
    omega

def step : Eqn → Cmd → Option Eqn × Nat
  | (.var i::u,v),.eraseL =>
    let a := replace i [] u
    let b := replace i [] v
    (some (a.1,b.1),1+a.2+b.2)
  | (u,.var i::v),.eraseR =>
    let a := replace i [] u
    let b := replace i [] v
    (some (a.1,b.1),1+a.2+b.2)
  | (x::u,y::v),.cancel =>
    let p := eqSym x y
    (if p.1 then some (u,v) else none,1+p.2)
  | (.var i::u,y::v),.extendL =>
    let p := eqSym y (.var i)
    if p.1 then (none,1+p.2)
    else
      let a := replace i [y,.var i] u
      let b := replace i [y,.var i] v
      (some (.var i::a.1,b.1),1+p.2+a.2+b.2)
  | (y::u,.var i::v),.extendR =>
    let p := eqSym y (.var i)
    if p.1 then (none,1+p.2)
    else
      let a := replace i [y,.var i] u
      let b := replace i [y,.var i] v
      (some (a.1,.var i::b.1),1+p.2+a.2+b.2)
  | _,_ => (none,1)

theorem step_eq (e : Eqn) (c : Cmd) : (step e c).1 = runCmd e c := by
  unfold step runCmd
  split <;> simp [(eqSym_spec _ _).1,replace_eq,erase,ext] <;> first | grind | (split <;> rfl)

def stepLimit (N : Nat) := N+5 + N*(N+3)

private theorem scan_width {N : Nat} {e : Eqn} (width : Width N e) (i : Nat) (r w : Word)
    (sub : w ⊆ e.1 ++ e.2) :
    (replace i r w).2 ≤ w.length*(N+3)+1 :=
  replace_bound i r w N (fun _ m => width _ (sub m))

theorem step_bound (e : Eqn) (c : Cmd) (N : Nat)
    (len : size e ≤ N) (width : Width N e) :
    (step e c).2 ≤ stepLimit N := by
  have bound {u v : Word} (a : u ⊆ e.1 ++ e.2) (b : v ⊆ e.1 ++ e.2)
      (l : u.length + v.length ≤ size e) (i : Nat) (t : Word) :
      (replace i t u).2 + (replace i t v).2 ≤ N*(N+3)+2 := by
    have left := scan_width width i t u a
    have right := scan_width width i t v b
    have h := Nat.mul_le_mul_right (N+3) (Nat.le_trans l len)
    rw [Nat.add_mul] at h
    omega
  have cmp {a : Sym} (b : Sym) (m : a ∈ e.1 ++ e.2) : (eqSym a b).2 ≤ N+2 :=
    Nat.le_trans (eqSym_spec _ _).2 (Nat.add_le_add_right (width _ m) _)
  unfold stepLimit
  unfold step
  split
  · rename_i i u v
    have h := bound (u := u) (v := v) (by simp [List.subset_def]; grind)
      (by simp [List.subset_def]; grind) (by simp [size]) i []
    dsimp only
    omega
  · rename_i u i v
    have h := bound (u := u) (v := v) (by simp [List.subset_def]; grind)
      (by simp [List.subset_def]; grind) (by simp [size]) i []
    dsimp only
    omega
  · rename_i x u y v
    have h := cmp (a := x) y (by simp)
    dsimp only
    omega
  · rename_i i u y v
    have h := bound (u := u) (v := v) (by simp [List.subset_def]; grind)
      (by simp [List.subset_def]; grind) (by simp [size]; omega) i [y,.var i]
    have d := cmp (a := y) (.var i) (by simp)
    dsimp only
    split <;> omega
  · rename_i y u i v
    have h := bound (u := u) (v := v) (by simp [List.subset_def]; grind)
      (by simp [List.subset_def]; grind) (by simp [size]; omega) i [y,.var i]
    have d := cmp (a := y) (.var i) (by simp)
    dsimp only
    split <;> omega
  · dsimp only
    omega

def execute : Eqn → List Cmd → Bool × Nat
  | e,[] => (e.1.isEmpty && e.2.isEmpty,1)
  | e,c::cs =>
    let p := step e c
    match p.1 with
    | none => (false,p.2+1)
    | some z =>
      let r := execute z cs
      (r.1,p.2+1+r.2)

theorem execute_eq (e : Eqn) (cs : List Cmd) : (execute e cs).1 = verify e cs := by
  induction cs generalizing e with
  | nil =>
    obtain ⟨u,v⟩ := e
    cases u <;> cases v <;> simp [execute,verify,replay]
  | cons c cs ih =>
    cases h : runCmd e c <;> simp [execute,step_eq,h,ih,verify,replay]

theorem execute_bound (e : Eqn) (cs : List Cmd) (N : Nat)
    (len : size e ≤ N) (width : Width N e) (q : Quadratic e) :
    (execute e cs).2 ≤ cs.length * (stepLimit N + 1) + 1 := by
  induction cs generalizing e with
  | nil => simp [execute]
  | cons c cs ih =>
    have lim := step_bound e c N len width
    rw [List.length_cons,Nat.succ_mul]
    cases h : runCmd e c with
    | none => simp only [execute,step_eq,h]; omega
    | some z =>
      have a := runCmd_step h
      have wz : Width N z := fun x m => width x (a.symbols _ m)
      have az := ih z (Nat.le_trans (a.size_le q) len) wz (a.quadratic q)
      simp only [execute,step_eq,h]
      omega

end Qwe.Bit
