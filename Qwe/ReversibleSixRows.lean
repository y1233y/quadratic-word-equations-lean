import Qwe.FiveSixMatrix
import Qwe.TailSix

/-! The input enumeration for reversible six-name clearance. The lower
head is positive 5 or 6. All permutations and all signs of the remaining
five letters are allowed before checking that 1 occurs in one of the last two positions. -/
namespace Qwe.Rauzy.Promote
open Select Finite Inversion

namespace Check
variable {p : Local.Row} {s : State}

attribute [local instance] decBoth

private theorem late_bottom (v : Proper s) (h : Internal s) : 4 ≤ V s (X s) := by
  obtain ⟨i,j,e,p,a,ni,nj,_⟩ := h
  have y := y_mem v
  have mi := p.one.1.1
  have mj := p.two.1.1
  have me := a.1.1
  have i0 := v_ne v mi y p.one.1.2.2
  have e0 := v_ne v me y a.1.2.2
  have ei := v_ne v me mi ni
  have ej := v_ne v me mj nj
  have ij := p.down
  have jx : V s j < V s (X s) := p.two.2.2
  have ex : V s e < V s (X s) := a.2.2
  have := v_zero v
  omega

private theorem has_positive_one (v : Proper (state p)) (n : p.length = 6)
    (h : Internal (state p)) : 1 ∈ p ∧ 4 ≤ (p.map Int.natAbs).idxOf 1 := by
  have x : X (state p) = 1 := by simp only [X,state,pair,row_names,indices_top,n]; rfl
  have m := v.1.2.mem_iff.mp (x_mem v)
  have bound := late_bottom v h
  rw [V,x] at bound
  rw [x] at m
  change 1 ∈ names (p.map cell) at m
  change 4 ≤ (names (p.map cell)).idxOf 1 at bound
  rw [row_names] at m bound
  obtain ⟨y,m,e⟩ := List.mem_map.mp m
  obtain ⟨_,_,_,sh,_⟩ := h
  have eq : X (state p) = y.natAbs := x.trans e.symm
  have pos := nonnegative_of_positive_name v.1 m (by rw [←eq]; exact sh.first)
  exact ⟨by rwa [show y = 1 by omega] at m,bound⟩

def acceptsSix (s : State) :=
  let l := names s.1
  headsOK s && hasArm s &&
    (l.any fun i => internal s i && l.any fun j => internal s j && ordered s i j &&
      l.any fun e => decide (e ≠ i ∧ e ≠ j ∧ Both s e) &&
        nonsingular (mat s) [X s,Y s,i,j,e])

private theorem full_test {M : Matrix} {l : List Nat} (full : Full M l) :
    nonsingular M l = true := by
  apply List.all_eq_true.mpr
  intro x _
  rw [Bool.not_eq_true']
  exact Bool.eq_false_iff.mpr (fun h => singular h full)

theorem acceptsSix_yes (h : Internal s) (a : ∃ w, Arm s w) : acceptsSix s = true := by
  obtain ⟨i,j,e,b,o,d1,d2,full⟩ := h
  simp only [acceptsSix,headsOK,internal,ordered,List.any_eq_true,Bool.and_eq_true,decide_eq_true_eq]
  exact ⟨⟨⟨b.first,b.second⟩,hasArm_yes a⟩,i,b.one.1.1,⟨b.minus,b.one⟩,j,b.two.1.1,
    ⟨⟨b.minus',b.two⟩,b.up,b.down⟩,e,o.1.1,⟨d1,d2,o⟩,full_test full⟩

/-- Exchange 5 and 6 when the lower head is 5. -/
def swap56 (i : Nat) := if i = 5 then 6 else if i = 6 then 5 else i

def rowGroup (x : Int) (f : Nat → Nat) :=
  ((Entry.orders 5).flatMap fun l => (signs (l.map f)).map (List.cons x)).filter
    (fun r => decide (1 ∈ r ∧ 4 ≤ (r.map Int.natAbs).idxOf 1) && acceptsSix (state r))

def reversibleRows := rowGroup 5 swap56 ++ rowGroup 6 id

private theorem in_group {x : Int} {r : Local.Row} {f : Nat → Nat}
    (invol : ∀ i, f (f i) = i)
    (pr : ((r.map Int.natAbs).map f).Perm (Local.indices 5))
    (ok : decide (1 ∈ x::r ∧ 4 ≤ ((x::r).map Int.natAbs).idxOf 1) &&
      acceptsSix (state (x::r)) = true) : x::r ∈ rowGroup x f := by
  refine List.mem_filter.mpr ⟨List.mem_flatMap.mpr
    ⟨_,Entry.included_order pr,List.mem_map.mpr ⟨r,?_,rfl⟩⟩,ok⟩
  rw [List.map_map,show (f ∘ f) = id by funext i; exact invol i,List.map_id]
  exact signs_cover r

theorem rev_cover (v : Proper (state p)) (n : p.length = 6)
    (h : Internal (state p)) (a : ∃ w, Arm (state p) w)
    (head : p.headD 0 = 5 ∨ p.headD 0 = 6) : p ∈ reversibleRows := by
  have ok := (Bool.and_eq_true _ _).mpr ⟨decide_eq_true (has_positive_one v n h), acceptsSix_yes h a⟩
  have perm := v.1.2.symm
  simp only [state,pair,row_names,indices_top,n] at perm
  cases p with
  | nil => contradiction
  | cons x r =>
    rw [List.map_cons] at perm
    simp only [List.headD_cons] at head
    rcases head with rfl | rfl
    · have h := (perm.trans (by decide : (Local.indices 6).Perm [5,1,2,3,4,6])).cons_inv
      have swap : ∀ i, swap56 (swap56 i) = i := by
        intro i; unfold swap56; split <;> split <;> (try split) <;> omega
      exact List.mem_append_left _ (in_group swap (h.map swap56) ok)
    · have h := (perm.trans (by decide : (Local.indices 6).Perm [6,1,2,3,4,5])).cons_inv
      exact List.mem_append_right _ (in_group (f := id) (fun _ => rfl) (h.map id) ok)

end Check
end Qwe.Rauzy.Promote
