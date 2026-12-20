import Qwe.PromoteDefs

/-! Signed permutations for the two bounded forward searches of §10.3.
Five-letter inputs have one extra name on an arm. On six letters the
two positive heads are in opposite last positions, so only the four
internal positions need to be permuted and signed. -/
namespace Qwe.Rauzy.Promote.Check
open Select Finite

def signs : List Nat → List Local.Row
  | [] => [[]]
  | i::is =>
    let rs := signs is
    rs.map (fun l => -Int.ofNat i :: l) ++ rs.map (fun l => Int.ofNat i :: l)

theorem signs_cover (p : Local.Row) : p ∈ signs (p.map Int.natAbs) := by
  induction p with
  | nil => exact List.mem_cons_self
  | cons x p ih =>
    rw [List.map_cons,signs,List.mem_append]
    by_cases neg : x < 0
    · exact .inl (List.mem_map.mpr ⟨p,ih,by simp; omega⟩)
    · exact .inr (List.mem_map.mpr ⟨p,ih,by simp; omega⟩)

local instance decNeg (s : State) (i : Nat) : Decidable (Neg s i) := by
  unfold Select.Neg; infer_instance

local instance decOther (s : State) (i : Nat) : Decidable (Other s i) := by
  unfold Other Mem; infer_instance

local instance decBoth (s : State) (i : Nat) : Decidable (Both s i) := by
  unfold Both Left Right; infer_instance

local instance decArm (s : State) (i : Nat) : Decidable (Arm s i) := by
  unfold Arm Left Right; infer_instance

def headsOK (s : State) := decide (¬Neg s (X s) ∧ ¬Neg s (Y s))
def internal (s : State) (i : Nat) := decide (Neg s i ∧ Both s i)
def ordered (s : State) (i j : Nat) := decide (U s i < U s j ∧ V s i < V s j)
def shape (s : State) (i j : Nat) :=
  headsOK s && internal s i && internal s j && ordered s i j

def hasBase (s : State) :=
  let ns := names s.1
  headsOK s && ns.any fun i => internal s i && ns.any fun j => internal s j && ordered s i j

def hasArm (s : State) := (names s.1).any fun i => decide (Arm s i)
def clear (s : State) := (names s.1).all fun i =>
  decide (U s i ≤ U s (Y s) ∧ V s i ≤ V s (X s))
def extra (s : State) (i j e : Nat) := decide (Other s e ∧ e ≠ i ∧ e ≠ j)

variable {p : Local.Row} {s : State} {i j e : Nat}

theorem hasBase_yes (h : Base s) : hasBase s = true := by
  obtain ⟨i,j,b⟩ := h
  simp only [hasBase,headsOK,internal,ordered,Bool.and_eq_true,decide_eq_true_eq,List.any_eq_true]
  exact ⟨⟨b.first,b.second⟩,i,b.one.1.1,⟨b.minus,b.one⟩,j,b.two.1.1,⟨b.minus',b.two⟩,b.up,b.down⟩

theorem hasArm_yes (h : ∃ e, Arm s e) : hasArm s = true := by
  obtain ⟨e,a⟩ := h
  exact List.any_eq_true.mpr ⟨e,a.1.1,decide_eq_true a⟩

theorem shape_ok (h : shape s i j = true) : Shape s i j := by
  simp only [shape,headsOK,internal,ordered,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨x,y⟩,a,b⟩,c,d⟩,u,v⟩ := h
  exact ⟨x,y,b,d,a,c,u,v⟩

theorem clear_ok (h : clear s = true) : Clear s := by
  simp only [clear,List.all_eq_true,decide_eq_true_eq] at h
  exact ⟨fun i m => (h i m).1,fun i m => (h i m).2⟩

theorem extra_ok (h : extra s i j e = true) : Other s e ∧ e ≠ i ∧ e ≠ j :=
  of_decide_eq_true h

def fiveRows :=
  ((Entry.orders 5).flatMap signs).filter fun p => hasBase (state p) && hasArm (state p)

def sixRows :=
  ((Entry.orders 4).flatMap fun l =>
    (signs (l.map Nat.succ)).map fun m => 6 :: (m ++ [1])).filter fun p => hasBase (state p)

theorem covers5 (v : Proper (state p)) (n : p.length = 5) (h : Base (state p))
    (a : ∃ e, Arm (state p) e) : p ∈ fiveRows := by
  have perm := v.1.2.symm
  simp only [state,pair,row_names,indices_top,n] at perm
  exact List.mem_filter.mpr ⟨List.mem_flatMap.mpr
    ⟨_,Entry.included_order perm,signs_cover p⟩,by rw [hasBase_yes h,hasArm_yes a]; rfl⟩

theorem covers6 (h : Base (state p)) (ends : ∃ m : Local.Row, p = 6 :: (m ++ [1]) ∧
    (m.map Int.natAbs).Perm [2,3,4,5]) : p ∈ sixRows := by
  obtain ⟨m,rfl,perm⟩ := ends
  let l := m.map Int.natAbs
  have pos : ∀ i ∈ l, i ≠ 0 := by
    intro i hi e
    subst i
    exact (by decide : 0 ∉ [2,3,4,5]) (perm.mem_iff.mp hi)
  have adj : (l.map Nat.pred).map Nat.succ = l := by
    rw [List.map_map]
    calc
      _ = l.map id := List.map_congr_left (fun i hi => Nat.succ_pred (pos _ hi))
      _ = l := List.map_id _
  have ord : (l.map Nat.pred).Perm (Local.indices 4) := perm.map Nat.pred
  refine List.mem_filter.mpr ⟨List.mem_flatMap.mpr
    ⟨_,Entry.included_order ord,List.mem_map.mpr ⟨m,?_,rfl⟩⟩,hasBase_yes h⟩
  rw [adj]
  exact signs_cover m

end Qwe.Rauzy.Promote.Check
