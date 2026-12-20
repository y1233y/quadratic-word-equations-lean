import Qwe.PositiveRigid

/-! A polynomial pool of representatives obtained by fixing one
name at a time. All members of a family have the same slot table and
the same original black labels. -/
namespace Qwe.Rauzy.Plain

abbrev Pair := Row × Row
abbrev Class := Row → Row → Prop

structure Family (n p q : Nat) (P : Class) : Prop where
  valid : ∀ {u v}, P u v → Basic u v
  form : ∀ {u v}, P u v → Form p q u v
  size : ∀ {u v}, P u v → u.length = n
  perm : ∀ {u v w z}, P u v → P w z → u.Perm w
  same : ∀ {u v w z}, P u v → P w z → ∀ i j, Slot u v i j ↔ Slot w z i j

variable {x y k p q i j l n : Nat} {u v w z a b c d r s t : Row}
  {m : Kind} {P Q : Class} {pool : List Pair}

def Cover (P : Class) (pool : List Pair) (k : Nat) :=
  ∀ {u v}, P u v → ∃ r ∈ pool, Walk k u v r.1 r.2

def cross {α β : Type} (xs : List α) (ys : List β) : List (α × β) :=
  xs.flatMap (fun x => ys.map (x,·))

theorem cross_length {α β : Type} (xs : List α) (ys : List β) :
    (cross xs ys).length = xs.length * ys.length := by
  induction xs with
  | nil => simp [cross]
  | cons x xs ih =>
    change (ys.map (x,·) ++ cross xs ys).length = _
    rw [List.length_append,List.length_map,ih,List.length_cons,Nat.succ_mul,Nat.add_comm]

theorem cross_mem {α β : Type} {xs : List α} {ys : List β} {x : α} {y : β}
    (m : x ∈ xs) (n : y ∈ ys) : (x,y) ∈ cross xs ys :=
  List.mem_flatMap.mpr ⟨_,m,List.mem_map.mpr ⟨_,n,rfl⟩⟩

def samples (u : Row) : Nat → List Row
  | 0 => [[]]
  | k+1 => [] :: (cross u (samples u k)).map fun p => p.1 :: p.2

theorem samples_size (u : Row) (k : Nat) : (samples u k).length ≤ (u.length+1)^k := by
  induction k with
  | zero => simp [samples]
  | succ k ih =>
    rw [samples,List.length_cons,List.length_map,cross_length,Nat.pow_succ',Nat.succ_mul]
    exact Nat.add_le_add (Nat.mul_le_mul_left _ ih) (Nat.pow_pos (by omega))

theorem samples_hit (a u : Row) (sub : a ⊆ u) (k : Nat) : a.take k ∈ samples u k := by
  induction k generalizing a with
  | zero => simp [samples]
  | succ k ih =>
    cases a with
    | nil => simp [samples]
    | cons i a =>
      have h := ih a (fun _ m => sub (List.mem_cons_of_mem _ m))
      exact List.mem_cons_of_mem _ (List.mem_map.mpr
        ⟨_,cross_mem (sub List.mem_cons_self) h,rfl⟩)

def exceptions (P : Class) : Class := fun u v => P u v ∧ Exceptional u v
def ordinary (P : Class) : Class := fun u v => P u v ∧ ¬Exceptional u v

theorem Family.sub (f : Family n p q P) (g : ∀ {u v}, Q u v → P u v) : Family n p q Q :=
  ⟨fun e => f.valid (g e),fun e => f.form (g e),fun e => f.size (g e),
    fun l r => f.perm (g l) (g r),fun l r => f.same (g l) (g r)⟩

theorem Family.exceptions (f : Family n p q P) (base : P u v) :
    ∃ pool, pool.length ≤ (n+1)^3 * 2 ∧ Cover (Plain.exceptions P) pool 0 := by
  classical
  let keys := cross (samples u 3) [false,true]
  let R (k : Row × Bool) (p' : Pair) := P p'.1 p'.2 ∧ Code p q p'.1 p'.2 k
  let pick (k) := if h : ∃ r, R k r then Classical.choose h else (u,v)
  refine ⟨keys.map pick,?_,?_⟩
  · rw [List.length_map,←f.size base]
    unfold keys; rw [cross_length]
    exact Nat.mul_le_mul_right 2 (samples_size ..)
  intro w z y
  obtain ⟨wz,e⟩ := y
  obtain ⟨key,c⟩ := e.code (f.form wz)
  have inlist : key ∈ keys := by
    obtain ⟨a,rfl,_,eq⟩ := c
    have sub : a ⊆ u := fun i m =>
      (f.perm wz base).mem_iff.mp (List.mem_cons_of_mem _ (List.mem_append_left _ m))
    have mt := samples_hit a u sub 3
    exact cross_mem (eq.symm ▸ mt) (by cases key.2 <;> simp)
  have exist : ∃ r, R key r := ⟨(w,z),wz,c⟩
  have pk : R key (pick key) := by
    unfold pick
    rw [dite_eq_left exist]
    exact Classical.choose_spec exist
  have eq : (w,z) = pick key := c.rigid pk.2 (f.valid wz) (f.valid pk.1)
    ((f.size wz).trans (f.size pk.1).symm) (f.same wz pk.1)
  exact ⟨(w,z),eq.symm ▸ List.mem_map_of_mem inlist,.stay⟩

def children (P : Class) (m : Kind) (p q x : Nat) : Class :=
  fun w z => ∃ u v, P u v ∧ Reduced m p q x u v w z

theorem Family.children (f : Family n p q P) (m : Kind)
    (mx : ∀ {u v}, P u v → x ∈ u) :
    Family (n-1) p q (Plain.children P m p q x) := by
  constructor
  · rintro _ _ ⟨_,_,_,s⟩; exact s.valid
  · rintro _ _ ⟨_,_,_,s⟩; exact s.shape
  · rintro _ _ ⟨u,v,a,s⟩
    have eq := s.len (f.valid a) (mx a)
    rw [f.size a] at eq; omega
  · rintro _ _ _ _ ⟨u,v,a,s⟩ ⟨w,z,b,t⟩
    exact s.perm.symm.trans (((f.perm a b).filter _).trans t.perm)
  · rintro r s t l ⟨u,v,e,a⟩ ⟨w,z,g,b⟩ i j
    by_cases ix : i = x
    · subst i
      have l₀ := a.shape
      have r₀ := b.shape
      obtain ⟨_,_,rfl,rfl⟩ := l₀
      obtain ⟨_,_,rfl,rfl⟩ := r₀
      exact iff_of_false (fun t => t.miss_left a.missing) (fun t => t.miss_left b.missing)
    by_cases jx : j = x
    · subst j
      obtain ⟨_,_,rfl,rfl⟩ := a.shape
      obtain ⟨_,_,rfl,rfl⟩ := b.shape
      exact iff_of_false (fun t => t.flip.miss_left
        (fun m => a.missing (a.valid.perm.mem_iff.mpr m)))
        (fun t => t.flip.miss_left (fun m => b.missing (b.valid.perm.mem_iff.mpr m)))
    exact (a.slots (f.valid e) ix jx).symm.trans
      ((f.same e g _ _).trans (b.slots (f.valid g) ix jx))

theorem Cover.expand (h : Cover (children P m p q x) pool k)
    (ready : ∀ {u v}, P u v → ∃ w z, Reduced m p q x u v w z) :
    ∃ big, big.length = pool.length ∧ Cover P big (16+k) := by
  let E (r : Pair) := (m.up p x r.1,m.down p x r.2)
  refine ⟨pool.map E,List.length_map _,?_⟩
  intro u v e
  obtain ⟨w,z,d⟩ := ready e
  obtain ⟨r,mr,path⟩ := h ⟨u,v,e,d⟩
  exact ⟨E r,List.mem_map_of_mem mr,d.path.join (m.lift p x path)⟩

end Qwe.Rauzy.Plain
