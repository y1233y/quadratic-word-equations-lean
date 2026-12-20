import Qwe.Parity

/-! Interleaving ordinary names with shifted gap labels. The cross
inversions only depend on the length of the row. -/
namespace Qwe.Rauzy.Parity

def weave (M : Nat) (l : Tag) (r : Row) :=
  r.flatMap fun x => [x.name, M + l x.gap]

def Below (M : Nat) (r : Row) := ∀ i ∈ names r, i < M

theorem weave_append (M : Nat) (l : Tag) (r t : Row) :
    weave M l (r++t) = weave M l r ++ weave M l t := List.flatMap_append

variable {M : Nat} {l : Tag} {r t : Row}

theorem weave_cons (M : Nat) (l : Tag) (x : Cell) (r : Row) :
    weave M l (x::r) = x.name :: (M + l x.gap) :: weave M l r := rfl

private theorem grouped (M : Nat) (l : Tag) (r : Row) :
    (weave M l r).Perm (names r ++ (tags l r).map (M + ·)) := by
  induction r with
  | nil => exact .nil
  | cons x r ih =>
    rw [weave_cons]
    exact .cons _ ((List.Perm.cons _ ih).trans List.perm_middle.symm)

theorem weave_perm (p : (names r).Perm (names t)) (q : (tags l r).Perm (tags l t)) :
    (weave M l r).Perm (weave M l t) :=
  (grouped M l r).trans ((p.append (q.map (M + ·))).trans (grouped M l t).symm)

theorem weave_nodup (br : Below M r) (nd : (names r).Nodup) (nt : (tags l r).Nodup) :
    (weave M l r).Nodup := by
  apply (grouped M l r).symm.nodup
  refine List.nodup_append.mpr ⟨nd,List.Pairwise.map _ (fun _ _ ne eq =>
    ne (Nat.add_left_cancel eq)) nt,?_⟩
  intro i hi j hj eq
  obtain ⟨k,_,rfl⟩ := List.mem_map.mp hj
  have := br _ hi
  omega

private theorem name_count (l : Tag) (r : Row) {i : Nat} (hi : i < M) :
    (weave M l r).countP (fun j => decide (j < i)) =
      (names r).countP (fun j => decide (j < i)) := by
  rw [(grouped M l r).countP_eq,List.countP_append]
  have no : ((tags l r).map (M + ·)).countP (fun j => decide (j < i)) = 0 := by
    apply List.countP_eq_zero.mpr
    intro j hj
    obtain ⟨k,_,rfl⟩ := List.mem_map.mp hj
    simp only [decide_eq_true_eq]
    omega
  rw [no,Nat.add_zero]

private theorem label_count (br : Below M r) (l : Tag) (i : Nat) :
    (weave M l r).countP (fun j => decide (j < M + i)) =
      r.length + (tags l r).countP (fun j => decide (j < i)) := by
  rw [(grouped M l r).countP_eq,List.countP_append]
  have all : (names r).countP (fun j => decide (j < M + i)) = (names r).length := by
    apply List.countP_eq_length.mpr
    intro j hj
    have := br j hj
    exact decide_eq_true (by omega)
  rw [all,List.countP_map]
  simp [Function.comp_def,names]

private def pairs : Nat → Nat
  | 0 => 0
  | n+1 => pairs n + n

private theorem count (br : Below M r) (l : Tag) :
    inv (weave M l r) = inv (names r) + inv (tags l r) + pairs r.length := by
  induction r with
  | nil => rfl
  | cons x r ih =>
    have hi := br x.name List.mem_cons_self
    have b : Below M r := fun _ h => br _ (List.mem_cons_of_mem _ h)
    have miss : ¬ (M + l x.gap < x.name) := by omega
    rw [weave_cons,inv,inv,label_count b,List.countP_cons,name_count l r hi,ih b]
    change _ = inv (x.name :: names r) + inv (l x.gap :: tags l r) + _
    rw [inv,inv,List.length_cons,pairs]
    simp only [decide_eq_true_eq,ite_eq_right miss]
    omega

theorem weave_parity (br : Below M r) (bt : Below M t) (len : r.length = t.length) :
    (inv (weave M l r) + inv (weave M l t)) % 2 =
      (inv (names r) + inv (names t) + inv (tags l r) + inv (tags l t)) % 2 := by
  rw [count br,count bt,len]
  omega

end Qwe.Rauzy.Parity
