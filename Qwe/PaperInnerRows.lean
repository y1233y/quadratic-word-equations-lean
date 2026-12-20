import Qwe.PaperInner
import Qwe.ReversibleSixRows

/-! §11.1. The three internal names force each positive head to
occupy one of the last two positions on the other row. Enumerate
these inputs using the direction of the extra chord. -/
namespace Qwe.Rauzy.PaperChord.Inner
open Select Finite Promote Promote.Check
variable {p : Local.Row} {s : State}

attribute [local instance] decBoth

private theorem late {s : State} (v : Proper s) (h : Inner s) : 4 ≤ U s (Y s) := by
  obtain ⟨i,j,e,p,a,ni,nj,_⟩ := h
  have x := x_mem v
  have mi := p.one.1.1
  have mj := p.two.1.1
  have me := a.1.1
  have i0 := u_ne mi x p.one.1.2.1
  have e0 := u_ne me x a.1.2.1
  have ei := u_ne me mi ni
  have ej := u_ne me mj nj
  have ij := p.up
  have jy : U s j < U s (Y s) := p.two.2.1
  have ey : U s e < U s (Y s) := a.2.1
  have := u_zero v
  omega

private theorem tail (v : Proper (state p)) (n : p.length = 6)
    (h : Inner (state p)) : p.headD 0 = 5 ∨ p.headD 0 = 6 := by
  have bound := late v h
  obtain ⟨_,_,_,sh,_⟩ := h
  have top : names (state p).1 = [1,2,3,4,5,6] := by
    simp only [state,pair,row_names,indices_top,n]; rfl
  have y := y_mem v
  rw [Mem,top] at y
  rw [U,top] at bound
  have last : Y (state p) = 5 ∨ Y (state p) = 6 := by
    generalize Y (state p) = k at *
    simp only [List.mem_cons,List.not_mem_nil,or_false] at y
    rcases y with rfl|rfl|rfl|rfl|rfl|rfl <;> first | decide | contradiction
  obtain ⟨x,u,rfl⟩ := List.exists_cons_of_ne_nil (show p ≠ [] by rintro rfl; contradiction)
  have pos := nonnegative_of_positive_name v.1 (x := x) List.mem_cons_self sh.second
  change x.natAbs = 5 ∨ x.natAbs = 6 at last
  change x = 5 ∨ x = 6
  omega

private theorem late_bottom (v : Proper s) (h : Inner s) : 4 ≤ V s (X s) := by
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
    (h : Inner (state p)) : 1 ∈ p ∧ 4 ≤ (p.map Int.natAbs).idxOf 1 := by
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

def accepts (s : State) :=
  let l := names s.1
  headsOK s && hasArm s &&
    (l.any fun i => internal s i && l.any fun j => internal s j && ordered s i j &&
      l.any fun e => decide (e ≠ i ∧ e ≠ j ∧ Both s e) &&
        decide (Same s i j e))

theorem accepts_yes (h : Inner s) (a : ∃ w, Arm s w) : accepts s = true := by
  obtain ⟨i,j,e,b,o,d1,d2,same⟩ := h
  simp only [accepts,headsOK,internal,ordered,List.any_eq_true,Bool.and_eq_true,decide_eq_true_eq]
  exact ⟨⟨⟨b.first,b.second⟩,hasArm_yes a⟩,i,b.one.1.1,⟨b.minus,b.one⟩,j,b.two.1.1,
    ⟨⟨b.minus',b.two⟩,b.up,b.down⟩,e,o.1.1,⟨d1,d2,o⟩,same⟩

def rowGroup (x : Int) (f : Nat → Nat) :=
  ((Entry.orders 5).flatMap fun l => (signs (l.map f)).map (List.cons x)).filter
    (fun r => decide (1 ∈ r ∧ 4 ≤ (r.map Int.natAbs).idxOf 1) && accepts (state r))

def inputs := rowGroup 5 swap56 ++ rowGroup 6 id

private theorem in_group {x : Int} {r : Local.Row} {f : Nat → Nat}
    (invol : ∀ i, f (f i) = i)
    (pr : ((r.map Int.natAbs).map f).Perm (Local.indices 5))
    (ok : decide (1 ∈ x::r ∧ 4 ≤ ((x::r).map Int.natAbs).idxOf 1) &&
      accepts (state (x::r)) = true) : x::r ∈ rowGroup x f := by
  refine List.mem_filter.mpr ⟨List.mem_flatMap.mpr
    ⟨_,Entry.included_order pr,List.mem_map.mpr ⟨r,?_,rfl⟩⟩,ok⟩
  rw [List.map_map,show (f ∘ f) = id by funext i; exact invol i,List.map_id]
  exact signs_cover r

theorem cover (v : Proper (state p)) (n : p.length = 6)
    (h : Inner (state p)) (a : ∃ w, Arm (state p) w)
    : p ∈ inputs := by
  have head := tail v n h
  have ok := (Bool.and_eq_true _ _).mpr ⟨decide_eq_true (has_positive_one v n h), accepts_yes h a⟩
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

end Qwe.Rauzy.PaperChord.Inner
