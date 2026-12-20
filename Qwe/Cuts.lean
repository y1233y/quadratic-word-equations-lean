import Qwe.Letters

/-!
# Transport of interior cuts to letters (§4.3)

The first letter is separate for the left reading, and the last letter
is separate for the right reading. All remaining ports in the respective
rows are precisely the images of the interior cuts, in order.
-/
namespace Qwe.Dual

namespace Cut

def put (b : Bool) (a : LP) (l : List LP) := if b then l ++ [a] else a :: l

def live (g : Val) (u : List Occ) :=
  ∀ x d, Sum.inr (x,d) ∈ u → g x ≠ []

theorem single (g : Val) (a : Occ) (h : live g [a]) (b : Bool) :
    letters g a = put b (outer g b a) ((inner g a).map (transport g b)) := by
  rcases a with c | ⟨x,d⟩
  · cases b <;> rfl
  have ne := h x d (by simp)
  have pos : 0 < len g x := List.length_pos_of_mem (List.exists_mem_of_ne_nil _ ne).choose_spec
  obtain ⟨n,en⟩ : ∃ n, len g x = n + 1 := ⟨len g x - 1, by omega⟩
  cases b
  · simp only [letters,ins,dots,inner,outer,explicit,put,en,Nat.add_sub_cancel]
    rw [List.range_succ_eq_map]
    simp [transport,push,Function.comp_def]
  · simp only [letters,ins,dots,inner,outer,explicit,put,en,Nat.add_sub_cancel]
    rw [List.range_succ]
    simp [transport,push,Function.comp_def]

theorem cons_end (x y : Occ) (u : List Occ) :
    endAt true (x :: y :: u) = endAt true (y :: u) := by
  simp [endAt]

theorem row (g : Val) (u : List Occ) (ne : u ≠ []) (h : live g u) (b : Bool) :
    lr g u = put b (outer g b (endAt b u)) ((cuts g u).map (transport g b)) := by
  induction u with
  | nil => contradiction
  | cons x u ih =>
    have hx : live g [x] := by
      intro i d m
      exact h _ _ (List.mem_cons.mpr (.inl (List.mem_singleton.mp m)))
    have one := single g x hx b
    cases u with
    | nil =>
      change letters g x ++ [] = _
      rw [List.append_nil,one]
      cases b <;> rfl
    | cons y u =>
      have hr : live g (y::u) := fun i d m => h _ _ (List.mem_cons_of_mem _ m)
      change letters g x ++ lr g (y::u) = _
      rw [one,ih (by simp) hr,cuts,List.map_append,List.map_cons]
      cases b with
      | false => rfl
      | true =>
        rw [cons_end]
        simp [put,transport,pick]

theorem length (g : Val) (u : List Occ) (ne : u ≠ []) (h : live g u) :
    (lr g u).length = (cuts g u).length + 1 := by
  rw [row g u ne h false]
  simp [put]

def ends (g : Val) (b : Bool) (e : List Occ × List Occ) :=
  (outer g b (endAt b e.1),outer g b (endAt b e.2))

theorem one {g : Val} {e : List Occ × List Occ}
    (ok : e.1 ≠ [] ∧ e.2 ≠ [] ∧ live g (e.1 ++ e.2) ∧
      eval g (e.1.map untag) = eval g (e.2.map untag)) (b : Bool) :
    ((lr g e.1).zip (lr g e.2)).Perm
       (ends g b e :: ((cuts g e.1).zip (cuts g e.2)).map
         (Prod.map (transport g b) (transport g b))) ∧
    (cuts g e.1).length = (cuts g e.2).length := by
  obtain ⟨l,r,h,he⟩ := ok
  have hl : live g e.1 := fun x d m => h x d (List.mem_append_left _ m)
  have hr : live g e.2 := fun x d m => h x d (List.mem_append_right _ m)
  have eq := Letter.length_eq he
  rw [length _ _ l hl, length _ _ r hr] at eq
  have ce := Nat.add_right_cancel eq
  refine ⟨?_,ce⟩
  rw [row _ _ l hl b,row _ _ r hr b,← List.zip_map]
  cases b with
  | false => exact .rfl
  | true =>
    simp only [put,↓reduceIte]
    rw [List.zip_append (by simpa only [List.length_map] using ce)]
    simp [ends]

end Cut

theorem cuts_spec {g : Val} {r : Rows} (ok : soundRows g r) (b : Bool) :
    ((matchRows (lr g) r).Perm
      ((heads r b).map (Prod.map (outer g b) (outer g b)) ++
       (matchRows (cuts g) r).map (Prod.map (transport g b) (transport g b)))) ∧
    (∀ e ∈ r, (cuts g e.1).length = (cuts g e.2).length) := by
  refine ⟨?_,fun e m => (Cut.one (ok e m) b).2⟩
  induction r with
  | nil => exact .rfl
  | cons e r ih =>
    have one := (Cut.one (ok e (by simp)) b).1
    have tail := ih (fun f m => ok f (List.mem_cons_of_mem _ m))
    let f := Prod.map (outer g b) (outer g b)
    let t := Prod.map (transport g b) (transport g b)
    let u := (cuts g e.1).zip (cuts g e.2)
    change (((lr g e.1).zip (lr g e.2)) ++ matchRows (lr g) r).Perm
      (Cut.ends g b e :: ((heads r b).map f ++ (u ++ matchRows (cuts g) r).map t))
    rw [List.map_append]
    exact (one.append tail).trans (.cons _ (List.perm_append_comm_assoc _ _ _))

end Qwe.Dual
