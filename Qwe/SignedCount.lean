import Qwe.SignedStep

/-! Incidence and size accounting for signed prefix operations. -/
namespace Qwe.Signed

@[simp] theorem replaceSys_cons (σ : Substitution) (e : Row × Row) (s : Sys) :
    replaceSys σ (e::s) =
      (replaceRow σ e.1,replaceRow σ e.2) :: replaceSys σ s := rfl

@[simp] theorem replaceSys_length (σ : Substitution) (s : Sys) :
    (replaceSys σ s).length = s.length := List.length_map _

@[simp] theorem remove_token (x : Nat) (a : Token) :
    replaceToken (remove x) a = if a.1 = .var x then [] else [a] := by
  rcases a with ⟨_ | _,b⟩ <;> cases b <;> simp [replaceToken,remove,bar] <;> split <;> rfl

theorem remove_free {x : Nat} {u : Row} (free : Free x u) : replaceRow (remove x) u = u := by
  induction u with
  | nil => rfl
  | cons a u ih =>
    rw [replace_cons,remove_token,ite_eq_right (free _ List.mem_cons_self),
      ih (fun _ m => free _ (List.mem_cons_of_mem _ m))]
    rfl

theorem remove_free_sys {x : Nat} {s : Sys} (free : FreeSys x s) : replaceSys (remove x) s = s := by
  induction s with
  | nil => rfl
  | cons e s ih =>
    obtain ⟨l,r⟩ := free e List.mem_cons_self
    rw [replaceSys_cons,remove_free l,remove_free r,ih (fun _ m => free _ (List.mem_cons_of_mem _ m))]

@[simp] theorem erase_count (i x : Nat) (u : Row) :
    count i (replaceRow (remove x) u) = if i = x then 0 else count i u := by
  induction u with
  | nil => simp [replaceRow]
  | cons a u ih =>
    by_cases h : a.1 = .var x
    · by_cases eq : i = x
      · subst i; simp [h,ih]
      · simp [h,ih,eq,Ne.symm eq,bit]
    · by_cases eq : i = x
      · subst i; simp [h,ih,bit]
      · simp [h,ih,eq]

theorem erase_len (x : Nat) (u : Row) :
    (replaceRow (remove x) u).length + count x u = u.length := by
  induction u with
  | nil => rfl
  | cons a u ih =>
    by_cases h : a.1 = .var x <;> simp [h,bit] <;> omega

private theorem lonely (x : Nat) (b : Bool) (y a : Token) (i : Nat) :
    count i (replaceToken (prepend x b [y]) a) = bit i a + bit x a * bit i y ∧
    (replaceToken (prepend x b [y]) a).length = 1 + bit x a := by
  rcases a with ⟨s,c⟩
  by_cases h : s = .var x
  · subst s
    by_cases eq : c = b
    · subst c
      rw [replace_winner]
      simp [bit,Nat.add_comm]
    · have neg : c = !b := by cases c <;> cases b <;> simp_all
      subst c
      rw [replace_mate]
      simp [bar,bit]
  · have free : Free x [(s,c)] := by simpa [Free]
    have e := replace_free free b [y]
    rw [replace_cons] at e
    have e' : replaceToken (prepend x b [y]) (s,c) = [(s,c)] := by
      simpa only [show replaceRow (prepend x b [y]) [] = [] from rfl,List.append_nil] using e
    rw [e']
    simp [bit,h]

@[simp] theorem ext_count (x : Nat) (b : Bool) (y : Token) (u : Row) (i : Nat) :
    count i (replaceRow (prepend x b [y]) u) = count i u + count x u * bit i y := by
  induction u with
  | nil => simp [replaceRow]
  | cons a u ih =>
    rw [replace_cons,count_append,ih,(lonely x b y a i).1,count_cons,count_cons,Nat.add_mul]
    omega

@[simp] theorem ext_length (x : Nat) (b : Bool) (y : Token) (u : Row) :
    (replaceRow (prepend x b [y]) u).length = u.length + count x u := by
  induction u with
  | nil => rfl
  | cons a u ih =>
    rw [replace_cons,List.length_append,ih,(lonely x b y a x).2,count_cons,List.length_cons]
    omega

private theorem side_replace (σ : Substitution) (s : Sys) :
    (replaceSys σ s).flatMap Prod.fst = replaceRow σ (s.flatMap Prod.fst) ∧
    (replaceSys σ s).flatMap Prod.snd = replaceRow σ (s.flatMap Prod.snd) := by
  induction s with
  | nil => exact ⟨rfl,rfl⟩
  | cons e s ih => simp [ih]

@[simp] theorem erase_L (x i : Nat) (s : Sys) :
    L i (replaceSys (remove x) s) = if i = x then 0 else L i s := by
  rw [L,(side_replace _ _).1,erase_count]; rfl

@[simp] theorem erase_R (x i : Nat) (s : Sys) :
    R i (replaceSys (remove x) s) = if i = x then 0 else R i s := by
  rw [R,(side_replace _ _).2,erase_count]; rfl

@[simp] theorem ext_L (x : Nat) (b : Bool) (y : Token) (s : Sys) (i : Nat) :
    L i (replaceSys (prepend x b [y]) s) = L i s + L x s * bit i y := by
  rw [L,(side_replace _ _).1,ext_count]; rfl

@[simp] theorem ext_R (x : Nat) (b : Bool) (y : Token) (s : Sys) (i : Nat) :
    R i (replaceSys (prepend x b [y]) s) = R i s + R x s * bit i y := by
  rw [R,(side_replace _ _).2,ext_count]; rfl

theorem erase_size (x : Nat) (s : Sys) :
    size (replaceSys (remove x) s) + L x s + R x s = size s := by
  induction s with
  | nil => rfl
  | cons e s ih =>
    have hl := erase_len x e.1
    have hr := erase_len x e.2
    simp only [replaceSys_cons,size_cons,L_cons,R_cons,span]
    omega

theorem ext_size (x : Nat) (b : Bool) (y : Token) (s : Sys) :
    size (replaceSys (prepend x b [y]) s) = size s + L x s + R x s := by
  induction s with
  | nil => rfl
  | cons e s ih =>
    simp only [replaceSys_cons,size_cons,L_cons,R_cons,span,ext_length,ih]
    omega

theorem winner_bounds {x : Nat} {b : Bool} {u v : Row} {s : Sys}
    (bal : Balanced (((.var x,b)::u,v)::s)) :
    count x u = 0 ∧ L x s = 0 ∧ count x v + R x s = 1 := by
  have eq := bal.bounds x
  simp only [L_cons,R_cons,count_cons,bit,↓reduceIte] at eq
  omega

theorem opposing_bounds {x : Nat} {b : Bool} {u v : Row} {s : Sys} {y : Token}
    (bal : Balanced (((.var x,b)::u,y::v)::s)) (hy : y.1 ≠ .var x) :
    count x u = 0 ∧ L x s = 0 ∧ count x v + R x s = 1 := by
  simpa only [count_cons,bit,ite_eq_right hy,Nat.zero_add] using winner_bounds bal

theorem Move.balanced {e f : Row × Row} {s t : Sys} (m : Move e s f t)
    (bal : Balanced (e::s)) : Balanced (f::t) := by
  induction m with
  | @erase x b u v s =>
    apply balanced_of_bounds
    intro i
    have hi := bal.bounds i
    by_cases eq : i = x
    · subst i; simp
    · simpa [eq,Ne.symm eq,bit] using hi
  | cancel =>
    apply balanced_of_bounds
    intro i
    simpa [bit] using bal.bounds i
  | @extend x b y u v s hy =>
    obtain ⟨hu,hs,hv⟩ := opposing_bounds bal hy
    apply balanced_of_bounds
    intro i
    have hi := bal.bounds i
    have delta := congrArg (· * bit i y) hv
    rw [Nat.add_mul,Nat.one_mul] at delta
    simp only [L_cons,R_cons,count_cons,ext_count,ext_L,ext_R,hu,hs,Nat.zero_mul] at hi ⊢
    omega
  | flip _ ih =>
    have old := bal.flip
    rw [← flip_cons,flip_flip] at old
    exact (ih old).flip

theorem Move.sizes {e f : Row × Row} {s t : Sys} (m : Move e s f t)
    (bal : Balanced (e::s)) : t.length = s.length ∧ size (f::t) ≤ size (e::s) := by
  induction m with
  | @erase x b u v s =>
    have l := erase_len x u
    have r := erase_len x v
    have z := erase_size x s
    simp only [replaceSys_length,size_cons,span,List.length_cons]
    exact ⟨trivial,by omega⟩
  | cancel => simp [span]; omega
  | @extend x b y u v s hy =>
    obtain ⟨hu,hs,hv⟩ := opposing_bounds bal hy
    simp only [replaceSys_length,size_cons,span,List.length_cons,ext_length,ext_size]
    exact ⟨trivial,by omega⟩
  | flip _ ih =>
    have old := bal.flip
    rw [← flip_cons,flip_flip] at old
    simpa only [flip_len,← flip_cons,flip_size] using ih old

end Qwe.Signed
