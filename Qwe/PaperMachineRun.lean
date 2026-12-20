import Qwe.PaperMachine

/-!
Operational semantics without annotations. A register holds a pointer to
a constructor cell. A call consumes one unit of the remaining budget,
which is threaded through the subcalls and never visible in registers.
Unrolling depth is only a termination device for the interpreter.
-/
namespace Qwe.Bit.Model
abbrev Run (A B : Type) := A → Nat → Option (B × Nat)
variable {A B C D X : Type}
abbrev Body (A B X C : Type) := Run A B → Run X C

def unroll (p : Body A B A B) : Nat → Run A B
  | 0 => fun _ _ => none
  | k+1 => fun x n => match n with
    | 0 => none
    | t+1 => p (unroll p k) x t

def run (p : Body A B A B) : Run A B := fun x n => unroll p n x n

/-- Finite procedure bodies. In particular the recursive call has no
access to an oracle for a solution or for the time of a subroutine. -/
inductive Code : {A B X C : Type} → Body A B X C → Prop
  | arg {A B X : Type} : Code (A := A) (B := B) (fun _ (x : X) n => some (x,n))
  | op {A B X C D : Type} {f : Body A B X C} {p : C → D} :
      Op p → Code f → Code (fun r x n => do
        let (v,m) ← f r x n
        return (p v,m))
  | pair {A B X C D : Type} {f : Body A B X C} {g : Body A B X D} :
      Code f → Code g → Code (fun r x n => do
        let (v,m) ← f r x n
        let (w,l) ← g r x m
        return ((v,w),l))
  | branch {A B X C : Type} {f : Body A B X Bool} {g h : Body A B X C} :
      Code f → Code g → Code h → Code (fun r x n => do
        let (v,m) ← f r x n
        if v then g r x m else h r x m)
  | bind {A B X C D : Type} {f : Body A B X C} {g : Body A B (X × C) D} :
      Code f → Code g → Code (fun r x n => do
        let (v,m) ← f r x n
        g r (x,v) m)
  | recur {A B X : Type} {f : Body A B X A} :
      Code f → Code (fun r x n => do
        let (v,m) ← f r x n
        r v m)
  | call {A B X C D : Type} {f : Body A B X C} {g : Body C D C D} :
      Code g → Code f → Code (fun r x n => do
        let (v,m) ← f r x n
        run g v m)

def Meets (f : X → C × Nat) (p : Run X C) (k : Nat) : Prop :=
  ∀ x n, (f x).2 ≤ k → (f x).2 ≤ n →
    ∃ l, p x n = some ((f x).1,l) ∧ (f x).2 + l ≥ n

def Realizes (f : A → B × Nat) : Prop :=
  ∃ p : Body A B A B, Code p ∧ ∀ k, Meets f (run p) k

def Correct (r : A → B × Nat) (f : X → C × Nat) (p : Body A B X C) :=
  ∀ k v, Meets r v k → Meets f (p v) k

theorem activation {g f : A → B × Nat} {p : Body A B A B}
    (step : Correct g f p) (ok : ∀ i, (f i).1 = (g i).1 ∧ (f i).2 < (g i).2) :
    ∀ k, Meets g (run p) k := by
  have aux : ∀ k, Meets g (unroll p k) k := by
    intro k
    induction k with
    | zero =>
      intro x n h _
      have := (ok x).2
      omega
    | succ k ih =>
      intro x n hk hn
      obtain ⟨e,lt⟩ := ok x
      cases n with
      | zero => omega
      | succ t =>
        obtain ⟨l,b,left⟩ := step k _ ih x t (by omega) (by omega)
        exact ⟨l,by rw [←e]; exact b,by omega⟩
  exact fun _ x n _ hn => aux n x n hn hn

theorem compile_block {r : A → B × Nat} {f : X → C × Nat} (b : Block r f) :
    ∃ p : Body A B X C, Code p ∧ Correct r f p := by
  induction b with
  | arg =>
    refine ⟨_,.arg,?_⟩
    intro k v hv x n _ _
    exact ⟨n,rfl,by simp⟩
  | op o _ ih =>
    obtain ⟨p,c,h⟩ := ih
    refine ⟨_,.op o c,?_⟩
    intro k v hv x n hk hn
    obtain ⟨l,e,a⟩ := h k v hv x n hk hn
    exact ⟨l,by simp [e],a⟩
  | pair _ _ ih jh =>
    obtain ⟨p,c,h⟩ := ih
    obtain ⟨q,d,j⟩ := jh
    refine ⟨_,.pair c d,?_⟩
    intro k v hv x n hk hn
    dsimp only at hk hn ⊢
    obtain ⟨m,e,a⟩ := h k v hv x n (by omega) (by omega)
    obtain ⟨l,b,z⟩ := j k v hv x m (by omega) (by omega)
    exact ⟨l,by simp [e,b],by omega⟩
  | @branch _ _ _ _ _ f _ _ _ _ _ ih jh lh =>
    obtain ⟨p,c,h⟩ := ih
    obtain ⟨q,d,j⟩ := jh
    obtain ⟨s,u,w⟩ := lh
    refine ⟨_,.branch c d u,?_⟩
    intro k v hv x n hk hn
    dsimp only at hk hn ⊢
    obtain ⟨m,e,a⟩ := h k v hv x n (by omega) (by omega)
    cases test : (f x).1 <;> simp only [test,Bool.false_eq_true,↓reduceIte] at hk hn ⊢
    · obtain ⟨l,b,z⟩ := w k v hv x m (by omega) (by omega)
      exact ⟨l,by simp [e,test,b],by omega⟩
    · obtain ⟨l,b,z⟩ := j k v hv x m (by omega) (by omega)
      exact ⟨l,by simp [e,test,b],by omega⟩
  | @bind _ _ _ _ _ _ f _ _ _ ih jh =>
    obtain ⟨p,c,h⟩ := ih
    obtain ⟨q,d,j⟩ := jh
    refine ⟨_,.bind c d,?_⟩
    intro k v hv x n hk hn
    dsimp only at hk hn ⊢
    obtain ⟨m,e,a⟩ := h k v hv x n (by omega) (by omega)
    obtain ⟨l,b,z⟩ := j k v hv (x,(f x).1) m (by omega) (by omega)
    exact ⟨l,by simp [e,b],by omega⟩
  | @recur _ _ _ _ f _ ih =>
    obtain ⟨p,c,h⟩ := ih
    refine ⟨_,.recur c,?_⟩
    intro k v hv x n hk hn
    dsimp only at hk hn ⊢
    obtain ⟨m,e,a⟩ := h k v hv x n (by omega) (by omega)
    obtain ⟨l,b,z⟩ := hv (f x).1 m (by omega) (by omega)
    exact ⟨l,by simp [e,b],by omega⟩
  | @call _ _ _ _ _ _ f _ _ _ ok _ ih jh =>
    obtain ⟨p,c,h⟩ := ih
    obtain ⟨q,d,j⟩ := jh
    refine ⟨_,.call c d,?_⟩
    intro k v hv x n hk hn
    dsimp only at hk hn ⊢
    obtain ⟨m,e,a⟩ := j k v hv x n (by omega) (by omega)
    obtain ⟨l,b,z⟩ := activation h ok k (f x).1 m (by omega) (by omega)
    exact ⟨l,by simp [e,b],by omega⟩

theorem compile {g : A → B × Nat} (h : Program g) : Realizes g := by
  obtain ⟨f,b,ok⟩ := h
  obtain ⟨p,code,correct⟩ := compile_block b
  exact ⟨p,code,activation correct ok⟩

end Qwe.Bit.Model
