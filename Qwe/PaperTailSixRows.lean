import Qwe.PaperInnerRows
import Qwe.FiniteInput

/-! §11.1. Complete the six-name enumeration for a same-direction
pair on an arbitrary path, including either tail. The top tail (path 1)
is reversed like paths 5 and 7 and the lower tail (path 8) is forward
like paths 2 and 4, so the same sign test applies. -/
namespace Qwe.Rauzy.PaperChord.TailSix
open Select Finite Promote Promote.Check
variable {s : State} {p : Local.Row}

private theorem heads (v : Proper (state p)) (n : p.length = 6) (h : Twisted (state p)) :
    (p.headD 0 = 4 ∨ p.headD 0 = 5 ∨ p.headD 0 = 6) ∧
    1 ∈ p ∧ 3 ≤ (p.map Int.natAbs).idxOf 1 := by
  obtain ⟨i,j,e,sh,_⟩ := h
  have up : 3 ≤ U (state p) (Y (state p)) := by
    have := u_ne sh.one.1.1 (x_mem v) sh.one.1.2.1
    have := u_zero v
    have := sh.up
    have : U (state p) j < U (state p) (Y (state p)) := sh.two.2.1
    omega
  have dn : 3 ≤ V (state p) (X (state p)) := by
    have := v_ne v sh.one.1.1 (y_mem v) sh.one.1.2.2
    have := v_zero v
    have := sh.down
    have : V (state p) j < V (state p) (X (state p)) := sh.two.2.2
    omega
  have top : names (state p).1 = [1,2,3,4,5,6] := by
    simp only [state,pair,row_names,indices_top,n]; rfl
  constructor
  · have y := y_mem v
    rw [Mem,top] at y
    rw [U,top] at up
    have last : Y (state p) = 4 ∨ Y (state p) = 5 ∨ Y (state p) = 6 := by
      generalize Y (state p) = k at *
      simp only [List.mem_cons,List.not_mem_nil,or_false] at y
      rcases y with rfl|rfl|rfl|rfl|rfl|rfl <;> first | decide | contradiction
    obtain ⟨x,u,rfl⟩ := List.exists_cons_of_ne_nil (show p ≠ [] by rintro rfl; contradiction)
    have pos := nonnegative_of_positive_name v.1 (x := x) List.mem_cons_self sh.second
    change x.natAbs = 4 ∨ x.natAbs = 5 ∨ x.natAbs = 6 at last
    change x = 4 ∨ x = 5 ∨ x = 6
    omega
  · have x : X (state p) = 1 := by rw [X,top]; rfl
    have m := v.1.2.mem_iff.mp (x_mem v)
    rw [V,x] at dn
    rw [x] at m
    change 1 ∈ names (p.map cell) at m
    change 3 ≤ (names (p.map cell)).idxOf 1 at dn
    rw [row_names] at m dn
    obtain ⟨y,m,e⟩ := List.mem_map.mp m
    have eq : X (state p) = y.natAbs := x.trans e.symm
    have pos := nonnegative_of_positive_name v.1 m (by rw [←eq]; exact sh.first)
    exact ⟨by rwa [show y = 1 by omega] at m,dn⟩

def hasTwist (s : State) :=
  let l := names s.1
  headsOK s && (l.any fun i => internal s i && l.any fun j => internal s j && ordered s i j &&
    l.any fun e => extra s i j e && decide (Same s i j e))

private theorem yes (h : Twisted s) : hasTwist s = true := by
  obtain ⟨i,j,e,b,o,u,w,same⟩ := h
  simp only [hasTwist,headsOK,internal,ordered,extra,List.any_eq_true,Bool.and_eq_true,
    decide_eq_true_eq]
  exact ⟨⟨b.first,b.second⟩,i,b.one.1.1,⟨b.minus,b.one⟩,j,b.two.1.1,
    ⟨⟨b.minus',b.two⟩,b.up,b.down⟩,e,o.1,⟨o,u,w⟩,same⟩

theorem interior (h : Inner.accepts s = true) : Inner s := by
  simp only [Inner.accepts,headsOK,internal,ordered,List.any_eq_true,Bool.and_eq_true,
    decide_eq_true_eq] at h
  obtain ⟨⟨⟨x,y⟩,_⟩,i,_,⟨u,m⟩,j,_,⟨⟨w,n⟩,a,b⟩,e,_,⟨q,r,t⟩,same⟩ := h
  exact ⟨i,j,e,⟨x,y,m,n,u,w,a,b⟩,t,q,r,same⟩

def swap4 (i : Nat) := if i = 4 then 6 else if i = 6 then 4 else i
def swap5 := swap56
def swap6 : Nat → Nat := id

def accept (p : Local.Row) :=
  decide (1 ∈ p ∧ 3 ≤ (p.map Int.natAbs).idxOf 1) && Local.irreducible p &&
  hasBase (state p) && hasArm (state p) && hasTwist (state p) && !Inner.accepts (state p)

def group (x : Int) (f : Nat → Nat) :=
  ((Entry.orders 5).flatMap fun l => (signs (l.map f)).map (List.cons x)).filter accept

def inputs := group 4 swap4 ++ group 5 swap5 ++ group 6 swap6

private theorem in_group {x : Int} {r : Local.Row} {f : Nat → Nat}
    (invol : ∀ i, f (f i) = i)
    (pr : ((r.map Int.natAbs).map f).Perm (Local.indices 5))
    (ok : accept (x::r) = true) : x::r ∈ group x f := by
  refine List.mem_filter.mpr ⟨List.mem_flatMap.mpr
    ⟨_,Entry.included_order pr,List.mem_map.mpr ⟨r,?_,rfl⟩⟩,ok⟩
  rw [List.map_map,show (f ∘ f) = id by funext i; exact invol i,List.map_id]
  exact signs_cover r

theorem cover (v : Proper (state p)) (n : p.length = 6)
    (h : Twisted (state p)) (a : ∃ w, Arm (state p) w)
    (no : ¬ Inner (state p)) : p ∈ inputs := by
  have ⟨head,late⟩ := heads v n h
  have base : Base (state p) := by obtain ⟨i,j,_,s,_⟩ := h; exact ⟨i,j,s⟩
  have ok : accept p = true := by
    simp only [accept,Bool.and_eq_true,decide_eq_true_eq,Bool.not_eq_true']
    exact ⟨⟨⟨⟨⟨late,test_irred v.1 v.2.2⟩,hasBase_yes base⟩,hasArm_yes a⟩,yes h⟩,
      Bool.eq_false_iff.mpr (fun e => no (interior e))⟩
  have perm := v.1.2.symm
  simp only [state,pair,row_names,indices_top,n] at perm
  cases p with
  | nil => contradiction
  | cons x r =>
    rw [List.map_cons] at perm
    simp only [List.headD_cons] at head
    simp only [inputs,List.mem_append]
    rcases head with rfl | rfl | rfl
    · have h := (perm.trans (by decide : (Local.indices 6).Perm [4,1,2,3,6,5])).cons_inv
      have swap : ∀ i, swap4 (swap4 i) = i := by
        intro i; unfold swap4; split <;> split <;> (try split) <;> omega
      exact .inl (.inl (in_group swap (h.map swap4) ok))
    · have h := (perm.trans (by decide : (Local.indices 6).Perm [5,1,2,3,4,6])).cons_inv
      have swap : ∀ i, swap5 (swap5 i) = i := by
        intro i; unfold swap5 swap56; split <;> split <;> (try split) <;> omega
      exact .inl (.inr (in_group swap (h.map swap5) ok))
    · have h := (perm.trans (by decide : (Local.indices 6).Perm [6,1,2,3,4,5])).cons_inv
      exact .inr (in_group (f := swap6) (fun _ => rfl) (h.map swap6) ok)

end Qwe.Rauzy.PaperChord.TailSix
