import Qwe.PaperReturnCells

/-! Transfer the finite insertion checks to arbitrary names, in either
orientation of the separated pair. -/
namespace Qwe.Rauzy.Return.Paper
open Select Template

variable {s : State} {d : Bool} {u : List Nat} {x y i : Nat}

private theorem has_cell {c : Local.Cell} {l : List Local.Cell} : l.contains c = true → c ∈ l := by
  have cell_eq {a b : Local.Cell} : (a == b) = true ↔ a = b := by
    cases a
    cases b
    simp [BEq.beq,Local.instBEqCell.beq]
  induction l with
  | nil => simp
  | cons i l ih =>
    rw [List.contains_cons,Bool.or_eq_true,cell_eq,List.mem_cons]
    grind

def number (s : State) (d : Bool) (u : List Nat) (x : Nat) :=
  if x ∈ u then slotOf (u.idxOf x) else cellOf (token s d u x)

def lt (s : State) (d : Bool) (x y : Nat) := decide (pos s d x < pos s d y)

structure Single (c : Local.Cell) : Prop where
  listed : c ∈ Local.cells
  bound : cellOf c = 16 ∨ Mem fifteen (cellOf c)
  minus : (!c.plus) = sign (cellOf c)
  order : ∀ i ∈ anchors,
    agrees (slotOf i) (cellOf c) (decide (i < c.up)) (decide (4-i < c.lo)) = true ∧
    agrees (cellOf c) (slotOf i) (!decide (i < c.up)) (!decide (4-i < c.lo)) = true

theorem basic (m : i ∈ anchors) :
    Mem fifteen (slotOf i) ∧ fixed i = sign (slotOf i) ∧
    ∀ j ∈ anchors, i = j ∨
      agrees (slotOf i) (slotOf j) (decide (i < j)) (decide (j < i)) = true := by
  have a := List.all_eq_true.mp anchors_pass _ m
  simp only [basicCheck,Bool.and_eq_true,Bool.or_eq_true,List.contains_iff_mem,
    beq_iff_eq,List.all_eq_true] at a
  exact ⟨a.1.1,a.1.2,a.2⟩

theorem single (h : Base s d u) (m : Mem s x) (no : x ∉ u) : Single (token s d u x) := by
  have test := List.all_eq_true.mp single_pass _ (h.token_option m no)
  simp only [singleCheck,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,
    List.contains_iff_mem,List.all_eq_true] at test
  rcases test with ((⟨p,bad⟩|hit)|⟨⟨⟨mem,le⟩,z⟩,all⟩)
  · have eq := h.plus m no p
    have equal : ((token s d u x).up == 5) = ((token s d u x).lo == 5) := by
      apply Bool.eq_iff_iff.mpr
      simpa using eq
    simp [equal] at bad
  · exact False.elim (h.one_ok m no (by simp [Local.required,hit]))
  · exact ⟨has_cell mem,le,z,all⟩

theorem pair (h : Base s d u) (mx : Mem s x) (fresh : x ∉ u)
    (my : Mem s y) (off : y ∉ u) (ne : x ≠ y) :
    agrees (cellOf (token s d u x)) (cellOf (token s d u y))
      (lt s d x y) (lt s (!d) x y) = true := by
  have test := List.all_eq_true.mp (List.all_eq_true.mp pair_pass _ (single h mx fresh).listed)
    _ (single h my off).listed
  have choices (b : Bool) : b ∈ [false,true] := by cases b <;> simp
  have z := List.all_eq_true.mp (List.all_eq_true.mp test _ (choices (lt s d x y)))
    _ (choices (lt s (!d) x y))
  have p : fits (token s d u x).up (token s d u y).up (lt s d x y) = true :=
    slot_fit h.std.ok u mx my ne d
  have q : fits (token s d u x).lo (token s d u y).lo (lt s (!d) x y) = true :=
    slot_fit h.std.ok u.reverse mx my ne (!d)
  simp only [p,q,Bool.and_self,Bool.not_true,Bool.false_or,Bool.or_eq_true,
    List.contains_iff_mem] at z
  exact z.resolve_right fun hit => h.two_ok mx fresh my off ne (by
    unfold lt at hit
    simp [Local.required,hit])

theorem info (h : Base s d u) (m : Mem s x) :
    (number s d u x = 16 ∨ Mem fifteen (number s d u x)) ∧
    Negative.negative (forget s) x = sign (number s d u x) := by
  unfold number
  split
  · rename_i yes
    have a := basic (h.idx yes)
    exact ⟨.inr a.1,(h.sign x yes).trans a.2.1⟩
  · rename_i no
    have a := single h m no
    exact ⟨a.bound,by simpa [token] using a.minus⟩

private theorem mixed (h : Base s d u) (hx : x ∈ u) (my : Mem s y) (hy : y ∉ u) :
    agrees (slotOf (u.idxOf x)) (cellOf (token s d u y)) (lt s d x y) (lt s (!d) x y) = true ∧
    agrees (cellOf (token s d u y)) (slotOf (u.idxOf x)) (lt s d y x) (lt s (!d) y x) = true := by
  have z := (single h my hy).order _ (h.idx hx)
  have a := (sorted_position h.std.ok h.top my hy).2 x hx
  have b := (sorted_position h.std.ok h.bot my (by simpa)).2 x (by simpa)
  rw [h.rev_idx hx] at b
  have opposite (r : Bool) : lt s r y x = !(lt s r x y) := by
    have diff := different h.std.ok.1 r (h.top.2.1 x hx) my (fun e => hy (e ▸ hx))
    apply Bool.eq_iff_iff.mpr
    simp [lt]; omega
  rw [opposite,opposite (!d)]
  simp only [lt,a,b]
  exact z

private theorem ordered (h : Base s d u) (hx : x ∈ u) (hy : y ∈ u) (ne : x ≠ y) :
    agrees (slotOf (u.idxOf x)) (slotOf (u.idxOf y)) (lt s d x y) (lt s (!d) x y) = true := by
  have c := ((basic (h.idx hx)).2.2 _ (h.idx hy)).resolve_left (idx_ne hx hy ne)
  have opp : u.Pairwise (fun i j => pos s (!d) j < pos s (!d) i) :=
    List.pairwise_reverse.mp h.bot.1
  have both {i j : Nat} (hi : i ∈ u) (hj : j ∈ u) (less : u.idxOf i < u.idxOf j) :
      pos s d i < pos s d j ∧ pos s (!d) j < pos s (!d) i := by
    have l := List.idxOf_lt_length_of_mem hi
    have r := List.idxOf_lt_length_of_mem hj
    exact ⟨by simpa only [List.getElem_idxOf] using
        List.pairwise_iff_getElem.mp h.top.1 _ _ l r less,
      by simpa only [List.getElem_idxOf] using
        List.pairwise_iff_getElem.mp opp _ _ l r less⟩
  rcases Nat.lt_or_gt_of_ne (idx_ne hx hy ne) with l|l
  · have ⟨a,b⟩ := both hx hy l
    simpa only [lt,l,a,Nat.not_lt_of_ge (Nat.le_of_lt b),Nat.not_lt_of_ge (Nat.le_of_lt l),
      decide_true,decide_false] using c
  · have ⟨a,b⟩ := both hy hx l
    simpa only [lt,l,b,Nat.not_lt_of_ge (Nat.le_of_lt a),Nat.not_lt_of_ge (Nat.le_of_lt l),
      decide_true,decide_false] using c

theorem comparison (h : Base s d u) (mx : Mem s x) (my : Mem s y) (ne : x ≠ y) :
    agrees (number s d u x) (number s d u y) (lt s d x y) (lt s (!d) x y) = true := by
  unfold number
  by_cases hx : x ∈ u <;> by_cases hy : y ∈ u <;> simp only [hx,hy,ite_true,ite_false]
  · exact ordered h hx hy ne
  · exact (mixed h hx my hy).1
  · exact (mixed h hy mx hx).2
  · exact pair h mx hx my hy ne

end Qwe.Rauzy.Return.Paper
