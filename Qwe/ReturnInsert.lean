import Qwe.ReturnCases

/-! Insert extra names into two sorted lists. The slot is the
number of fixed names preceding the new one. Inserting a second
name therefore adjusts its slot by at most one. -/
namespace Qwe.Rauzy.Return.Template
open Select
variable {s : State} {d : Bool} {u v : List Nat} {x y n : Nat}

def slot (s : State) (d : Bool) (u : List Nat) (x : Nat) :=
  u.countP (fun i => decide (pos s d i < pos s d x))

def sorted (s : State) (d : Bool) (u : List Nat) :=
  u.Pairwise (fun i j => pos s d i < pos s d j)

def place (s : State) (d : Bool) (u : List Nat) (x : Nat) :=
  add u (slot s d u x) x

def GoodList (s : State) (d : Bool) (u : List Nat) :=
  sorted s d u ∧ (∀ i ∈ u, Mem s i) ∧ u.head? = some (head s d)

theorem add_mem : y ∈ add u n x ↔ y = x ∨ y ∈ u := by
  have p : (add u n x).Perm (x::u) := by
    simpa only [add,List.take_append_drop] using
      (List.perm_middle (l₁ := u.take n) (l₂ := u.drop n) (a := x))
  exact p.mem_iff.trans List.mem_cons

theorem slot_add (i : Nat) :
    slot s d (add u n i) x = slot s d u x + (decide (pos s d i < pos s d x)).toNat := by
  have p : (add u n i).Perm (i::u) := by
    simpa only [add,List.take_append_drop] using
      (List.perm_middle (l₁ := u.take n) (l₂ := u.drop n) (a := i))
  unfold slot
  rw [p.countP_eq,List.countP_cons]
  split <;> simp_all

theorem slot_le (s : State) (d : Bool) (u : List Nat) (x : Nat) :
    slot s d u x ≤ u.length := List.countP_le_length

theorem slot_mono (u : List Nat) (lt : pos s d x < pos s d y) :
    slot s d u x ≤ slot s d u y := by
  unfold slot
  induction u with
  | nil => exact Nat.le_refl _
  | cons i u ih =>
    simp only [List.countP_cons,decide_eq_true_eq]
    split <;> split <;> omega

theorem slot_fit (p : Proper s) (u : List Nat)
    (mx : Mem s x) (my : Mem s y) (ne : x ≠ y) (b : Bool) :
    fits (slot s b u x) (slot s b u y) (decide (pos s b x < pos s b y)) = true := by
  have diff := different p.1 b mx my ne
  rcases Nat.lt_or_gt_of_ne diff with l|l
  · simp [fits,l,slot_mono u l]
  · simp [fits,Nat.not_lt_of_ge (Nat.le_of_lt l),slot_mono u l]

theorem slot_pos (p : Proper s) (a : GoodList s d u) (m : Mem s x) (miss : x ∉ u) :
    0 < slot s d u x := by
  obtain ⟨l,eq⟩ := List.head?_eq_some_iff.mp a.2.2
  have hit : head s d ∈ u := eq.symm ▸ List.mem_cons_self
  have ne := different p.1 d (head_mem p d) m (fun e => miss (e ▸ hit))
  have z := head_zero s d
  exact List.countP_pos_iff.mpr ⟨_,hit,decide_eq_true (by omega)⟩

private theorem slot_sort (h : sorted s d u)
    (off : ∀ i ∈ u, pos s d i ≠ pos s d x) :
    sorted s d (place s d u x) ∧
    ∀ i ∈ u, pos s d i < pos s d x ↔ u.idxOf i < slot s d u x := by
  induction u with
  | nil => simp [sorted,place,slot,add]
  | cons i u ih =>
    obtain ⟨prev,tail⟩ := List.pairwise_cons.mp h
    have away := off i List.mem_cons_self
    obtain ⟨good,info⟩ := ih tail (fun i m => off _ (List.mem_cons_of_mem _ m))
    have here : slot s d (i::u) x =
        slot s d u x + if pos s d i < pos s d x then 1 else 0 := by
      simp [slot,List.countP_cons]
    rcases Nat.lt_or_gt_of_ne away with lt|lt
    · rw [ite_eq_left lt] at here
      have eq : place s d (i::u) x = i :: place s d u x := by
        simp [place,here,add]
      refine ⟨?_,?_⟩
      · rw [eq]
        refine List.pairwise_cons.mpr ⟨?_,good⟩
        intro j hj
        rcases add_mem.mp hj with rfl|hj
        · exact lt
        · exact prev j hj
      · intro j hj
        rcases List.mem_cons.mp hj with rfl|hj
        · simp [here,lt]
        have ne : i ≠ j := fun e => by have b := prev j hj; rw [e] at b; omega
        simp [here,List.idxOf_cons,ne,info j hj]
    · have zero : slot s d (i::u) x = 0 := by
        apply List.countP_eq_zero.mpr
        intro j hj
        simp only [decide_eq_true_eq]
        rcases List.mem_cons.mp hj with rfl|hj
        · omega
        · exact Nat.not_lt_of_ge (Nat.le_of_lt (Nat.lt_trans lt (prev _ hj)))
      constructor
      · rw [place,zero]
        change sorted s d (x::i::u)
        refine List.pairwise_cons.mpr ⟨?_,h⟩
        intro j hj
        rcases List.mem_cons.mp hj with rfl|hj
        · exact lt
        · exact Nat.lt_trans lt (prev _ hj)
      · intro j hj
        have no := List.countP_eq_zero.mp zero j hj
        simpa [zero] using no

theorem sorted_position (p : Proper s) (a : GoodList s d u) (m : Mem s x) (miss : x ∉ u) :
    GoodList s d (place s d u x) ∧
    ∀ i ∈ u, pos s d i < pos s d x ↔ u.idxOf i < slot s d u x := by
  obtain ⟨h,g⟩ := slot_sort a.1
    (fun i hi => different p.1 d (a.2.1 i hi) m (fun e => miss (e ▸ hi)))
  refine ⟨⟨h,?_,?_⟩,g⟩
  · intro j hj
    rcases add_mem.mp hj with rfl|hj
    · exact m
    · exact a.2.1 _ hj
  · obtain ⟨l,eq⟩ := List.head?_eq_some_iff.mp a.2.2
    have pos := slot_pos p a m miss
    unfold place add
    generalize slot s d u x = n at *
    cases n with
    | zero => contradiction
    | succ => rw [eq]; rfl

theorem slot_last (p : Proper s) (a : GoodList s d u) (m : Mem s x) (miss : x ∉ u)
    (last : u.getLast? = some (head s (!d))) :
    slot s d u x = u.length ↔ pos s d (head s (!d)) < pos s d x := by
  have yes := (sorted_position p a m miss).2
  obtain ⟨w,eq⟩ := List.getLast?_eq_some_iff.mp last
  have z : head s (!d) ∈ u := by rw [eq]; simp
  rw [yes _ z]
  have fresh : head s (!d) ∉ w := by
    have h := a.1
    rw [eq,sorted,List.pairwise_append] at h
    intro bad
    exact Nat.lt_irrefl _ (h.2.2 _ bad _ List.mem_cons_self)
  have := slot_le s d u x
  rw [eq] at this ⊢
  simp [List.idxOf_append,fresh] at this ⊢
  omega

end Qwe.Rauzy.Return.Template
