import Qwe.Entry

/-! Appendix A.3. Reverse breadth-first layers. A row is in layer d
if it belongs to the target set or one of its successors is in layer d-1.
Use the existing path certificates for inclusion and compute nonmembership
at depth d-1 on a witness attaining each maximum. -/
namespace Qwe.Entry.Distance
open Local
set_option maxRecDepth 16384
set_option maxHeartbeats 32000000
set_option Elab.async false

def selections : List Nat → List (List Nat)
  | [] => [[]]
  | x :: xs =>
    let tail := selections xs
    tail ++ tail.map (x :: ·)

theorem listed (f : Nat → Bool) (xs : List Nat) : xs.filter f ∈ selections xs := by
  induction xs with
  | nil => exact List.mem_cons_self
  | cons x xs ih =>
    rw [selections,List.filter_cons]
    split
    · exact List.mem_append_right _ (List.mem_map_of_mem ih)
    · exact List.mem_append_left _ ih

def target (p : Row) : Bool :=
  (selections (indices p.length)).any fun k => project p k == some pattern

theorem target_iff (p : Row) : target p = true ↔ ∃ k, project p k = some pattern := by
  simp only [target,List.any_eq_true,beq_iff_eq]
  constructor
  · rintro ⟨k,_,eq⟩; exact ⟨k,eq⟩
  rintro ⟨k,eq⟩
  refine ⟨k,?_,eq⟩
  unfold project at eq
  split at eq
  next h =>
    simp only [Bool.and_eq_true,beq_iff_eq] at h
    exact h.1.1.symm ▸ listed (fun i => k.contains i) (indices p.length)
  contradiction

def layer : Nat → Row → Bool
  | 0, p => irreducible p && target p
  | d+1, p => irreducible p && (target p ||
      [false,true].any fun b => (move p b).any (layer d))

theorem reverse_bfs (d : Nat) (p : Row) : layer d p = true ↔ Goal p d := by
  induction d generalizing p with
  | zero =>
    rw [layer,Bool.and_eq_true,target_iff]
    constructor
    · rintro ⟨h,k,eq⟩; exact ⟨p,0,k,Nat.le_refl _,.stop h,eq⟩
    rintro ⟨q,j,k,le,path,eq⟩
    cases path with
    | stop hp => exact ⟨hp,k,eq⟩
    | step => omega
  | succ d ih =>
    simp only [layer,Bool.and_eq_true,Bool.or_eq_true,List.any_eq_true,
      Option.any_eq_true,target_iff,ih]
    constructor
    · rintro ⟨hp,⟨k,eq⟩ | ⟨b,_,q,m,r,j,k,le,path,eq⟩⟩
      · exact ⟨p,0,k,Nat.zero_le _,.stop hp,eq⟩
      · exact ⟨r,j+1,k,Nat.succ_le_succ le,.step hp m path,eq⟩
    rintro ⟨q,j,k,le,path,eq⟩
    cases path with
    | stop hp => exact ⟨hp,.inl ⟨k,eq⟩⟩
    | @step _ r _ b j hp m path =>
      exact ⟨hp,.inr ⟨b,by cases b <;> simp,r,m,q,j,k,Nat.le_of_succ_le_succ le,path,eq⟩⟩

def p4 : Row := [-3,-1,-4,2]
def p5 : Row := [-3,-1,5,2,-4]
def p6 : Row := [-3,-2,-5,-1,-6,4]

theorem far4 : layer 5 p4 = false := by decide +kernel
theorem far5 : layer 9 p5 = false := by decide +kernel
-- Split the same depth-13 computation into separate kernel checks.
-- The two children here are exactly the two successors tested by layer.
private theorem splitLayer {p : Row} {d : Nat} (here : target p = false)
    (a : layer d ((move p false).getD []) = false)
    (b : layer d ((move p true).getD []) = false) :
    layer (d+1) p = false := by
  have skip (x : Option Row) (h : layer d (x.getD []) = false) :
      x.any (layer d) = false := by
    cases x with
    | none => rfl
    | some => exact h
  simp only [layer, here, List.any_cons, skip _ a, skip _ b]
  simp

private theorem branch001000 : layer 7 [5,-4,1,2,-6,3] = false := by decide +kernel
private theorem branch001001 : layer 7 [-3,5,-4,1,-6,2] = false := by decide +kernel
private theorem branch00100 : layer 8 [-4,5,1,2,-6,3] = false :=
  splitLayer (by decide +kernel) branch001000 branch001001
private theorem branch001010 : layer 7 [-3,4,5,1,-6,2] = false := by decide +kernel
private theorem branch001011 : layer 7 [5,-2,3,4,-6,1] = false := by decide +kernel
private theorem branch00101 : layer 8 [5,-3,4,1,-6,2] = false :=
  splitLayer (by decide +kernel) branch001010 branch001011
private theorem branch0010 : layer 9 [5,-4,1,2,-6,3] = false :=
  splitLayer (by decide +kernel) branch00100 branch00101
private theorem branch001100 : layer 7 [-4,-3,5,1,-6,2] = false := by decide +kernel
private theorem branch001101 : layer 7 [5,-3,-2,4,-6,1] = false := by decide +kernel
private theorem branch00110 : layer 8 [5,-4,-3,1,-6,2] = false :=
  splitLayer (by decide +kernel) branch001100 branch001101
private theorem branch001110 : layer 7 [5,-4,-3,-6,-2,1] = false := by decide +kernel
private theorem branch00111 : layer 8 [-2,5,-4,-3,-6,1] = false :=
  splitLayer (by decide +kernel) branch001110 (by decide +kernel)
private theorem branch0011 : layer 9 [-3,5,-4,1,-6,2] = false :=
  splitLayer (by decide +kernel) branch00110 branch00111
private theorem branch001 : layer 10 [-4,5,1,2,-6,3] = false :=
  splitLayer (by decide +kernel) branch0010 branch0011
private theorem branch00 : layer 11 [-5,-1,2,3,-6,4] = false :=
  splitLayer (by decide +kernel) (by decide +kernel) branch001
private theorem branch0 : layer 12 [-2,-5,-1,3,-6,4] = false :=
  splitLayer (by decide +kernel) branch00 (by decide +kernel)
theorem far6 : layer 13 p6 = false :=
  splitLayer (by decide +kernel) branch0 (by decide +kernel)

theorem failures :
    ((required 4).filter (fun p => !hasA p)).length = 8 ∧
    ((required 5).filter (fun p => !hasA p)).length = 196 := by decide +kernel

end Qwe.Entry.Distance
