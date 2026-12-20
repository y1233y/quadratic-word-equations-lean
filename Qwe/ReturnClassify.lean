import Qwe.ReturnCode

/-! Consequences of the checked tables on arbitrary states. -/
namespace Qwe.Rauzy.Return.Template
open Select
variable {s : State} {d : Bool} {u : List Nat} {x y : Nat}

private theorem cell_eq {a b : Local.Cell} : (a == b) = true ↔ a = b := by
  cases a
  cases b
  simp [BEq.beq,Local.instBEqCell.beq]

private theorem has_cell {c : Local.Cell} {l : List Local.Cell} : l.contains c = true → c ∈ l := by
  induction l with
  | nil => simp
  | cons i l ih =>
    rw [List.contains_cons,Bool.or_eq_true,cell_eq,List.mem_cons]
    grind

theorem Base.idx (h : Base s d u) (m : x ∈ u) : u.idxOf x ∈ anchors := by
  change u.idxOf x ∈ List.range 5
  rw [List.mem_range,←h.len]
  exact List.idxOf_lt_length_of_mem m

theorem Base.nd (h : Base s d u) : u.Nodup :=
  h.top.1.imp (fun {i j} lt eq => by subst j; omega)

theorem Base.rev_idx (h : Base s d u) (m : x ∈ u) :
    u.reverse.idxOf x = 4 - u.idxOf x := by
  have sm := List.idxOf_lt_length_of_mem m
  have g : 4-u.idxOf x < u.reverse.length := by
    rw [List.length_reverse,h.len]; omega
  have nd : u.reverse.Nodup := (List.reverse_perm u).symm.nodup h.nd
  have key := nd.idxOf_getElem _ g
  rw [List.getElem_reverse] at key
  have num : u.length - 1 - (4-u.idxOf x) = u.idxOf x := by have := h.len; omega
  simp only [num,List.getElem_idxOf] at key
  exact key

theorem Base.token_option (h : Base s d u) (m : Mem s x) (no : x ∉ u) :
    token s d u x ∈ options := by
  have valid {u : List Nat} {d : Bool} (g : GoodList s d u) (len : u.length = 5)
      (miss : x ∉ u) : slot s d u x ∈ Local.indices 5 := by
    have lo := slot_pos h.std.ok g m miss
    have hi := slot_le s d u x
    rw [Local.indices,List.mem_map]
    exact ⟨slot s d u x - 1,List.mem_range.mpr (by omega),by omega⟩
  rw [options,List.mem_flatMap]
  refine ⟨_,valid h.top h.len no,List.mem_flatMap.mpr ⟨_,valid h.bot
    (by rw [List.length_reverse,h.len]) (by simpa),?_⟩⟩
  unfold token
  cases Negative.negative (forget s) x <;> simp

theorem Base.plus (h : Base s d u) (m : Mem s x) (no : x ∉ u)
    (hp : (token s d u x).plus = true) :
    (token s d u x).up = 5 ↔ (token s d u x).lo = 5 := by
  have p : Positive s x := by simpa [token,Positive] using hp
  have after (b : Bool) (miss : x ≠ head s (!b)) :
      pos s b (head s (!b)) < pos s b x ↔ ¬Active s x := by
    have ne := different h.std.ok.1 b m (head_mem h.std.ok (!b)) miss
    constructor
    · intro lt ax
      exact Nat.not_lt_of_ge (h.std.last b x ax) lt
    · intro n
      have inv : ¬pos s b x < pos s b (head s (!b)) :=
        fun w => n (full_inner h.std m p ⟨_,h.std.live (!b),w⟩)
      omega
  have top : u.getLast? = some (head s (!d)) := by
    have := h.bot.2.2
    simpa using this
  have bot : u.reverse.getLast? = some (head s (!(!d))) := by simpa using h.top.2.2
  have n (b : Bool) (l : List Nat) (g : l.getLast? = some (head s (!b))) (no : x ∉ l) :
      x ≠ head s (!b) := by
    intro e
    subst x
    obtain ⟨v,eq⟩ := List.getLast?_eq_some_iff.mp g
    apply no; rw [eq]; simp
  have rev : x ∉ u.reverse := by simpa
  have one := (slot_last h.std.ok h.top m no top).trans (after d (n d u top no))
  have two := (slot_last h.std.ok h.bot m rev bot).trans (after (!d) (n _ _ bot rev))
  rw [h.len] at one
  rw [List.length_reverse,h.len] at two
  exact one.trans two.symm

structure Certified (c : Local.Cell) : Prop where
  mem : c ∈ Local.cells
  bound : label c ≤ 8
  diag : (!c.plus) = entry (label c) (label c)
  edge : ∀ i ∈ anchors,
    (decide (i < c.up) ^^ decide (4-i < c.lo)) = entry (anchor i) (label c)

theorem Base.cert (h : Base s d u) (m : Mem s x) (no : x ∉ u) :
    Certified (token s d u x) := by
  have test := List.all_eq_true.mp singles_checked _ (h.token_option m no)
  simp only [firstCheck,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq,
    List.contains_iff_mem,List.all_eq_true] at test
  rcases test with ((⟨p,bad⟩|hit)|⟨⟨⟨mem,le⟩,z⟩,all⟩)
  · have eq := h.plus m no p
    have equal : ((token s d u x).up == 5) = ((token s d u x).lo == 5) := by
      apply Bool.eq_iff_iff.mpr
      simpa using eq
    simp [equal] at bad
  · exact False.elim (h.one_ok m no (by simp [Local.required,hit]))
  · exact ⟨has_cell mem,le,z,all⟩

theorem Base.pair (h : Base s d u) (mx : Mem s x) (fresh : x ∉ u)
    (my : Mem s y) (off : y ∉ u) (ne : x ≠ y)
    (nz : label (token s d u x) ≠ 0 ∨ label (token s d u y) ≠ 0) :
    (decide (pos s d x < pos s d y) ^^ decide (pos s (!d) x < pos s (!d) y)) =
      entry (label (token s d u x)) (label (token s d u y)) := by
  have test := List.all_eq_true.mp (List.all_eq_true.mp doubles_checked _ (h.cert mx fresh).mem)
    _ (h.cert my off).mem
  let a := decide (pos s d x < pos s d y)
  let b := decide (pos s (!d) x < pos s (!d) y)
  have choices (b : Bool) : b ∈ [false,true] := by cases b <;> simp
  have z := List.all_eq_true.mp (List.all_eq_true.mp test a (choices _)) b (choices _)
  have p : fits (token s d u x).up (token s d u y).up a = true :=
    slot_fit h.std.ok u mx my ne d
  have q : fits (token s d u x).lo (token s d u y).lo b = true :=
    slot_fit h.std.ok u.reverse mx my ne (!d)
  simp only [p,q,Bool.and_self,Bool.not_true,Bool.false_or,Bool.or_eq_true,
    Bool.and_eq_true,beq_iff_eq,List.contains_iff_mem] at z
  rcases z with (⟨z₁,z₂⟩|ok)|hit
  · exact False.elim (nz.elim (fun n => n z₁) (fun n => n z₂))
  · exact ok
  · exact False.elim (h.two_ok mx fresh my off ne (by simp [Local.required,hit,a,b]))

end Qwe.Rauzy.Return.Template
