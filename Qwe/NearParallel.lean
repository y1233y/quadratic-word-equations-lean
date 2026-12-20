import Qwe.NearClique

/-! A forbidden adjacency gives the very same edge in the two
matching lists. The two lists can traverse that edge oppositely. -/
namespace Qwe.Rauzy.Near
open Select Diagram
variable {F : Frame} {m : Place} {s : State} {a b : Point}
  {x y : Nat} {u : Row} {z : Point}

private theorem gap_next (m : Place) (z : Point) (hy : y ∈ names u)
    (eq : (names u).idxOf y = (names u).idxOf x + 1) :
    (m x (!signAt u x),m y (signAt u y)) ∈ endpoints (gaps m z u) := by
  induction u with
  | nil => contradiction
  | cons c u ih =>
    have cy : c.name ≠ y := by
      intro e; subst y
      simp [names] at eq
    have my : y ∈ names u := (List.mem_cons.mp hy).resolve_left cy.symm
    have eq' : (names u).idxOf y = (names (c::u)).idxOf x := by
      simpa [names,List.idxOf_cons,cy] using eq
    rw [signAt_cons,signAt_cons,ite_eq_right cy.symm]
    by_cases cx : c.name = x
    · subst x
      have zero : (names u).idxOf y = 0 := by simpa [names] using eq'
      cases u with
      | nil => contradiction
      | cons d u =>
        have e : d.name = y := by
          by_cases ne : d.name = y
          · exact ne
          simp [names,List.idxOf_cons,ne] at zero
        subst y
        simp only [signAt_cons,ite_true]
        exact List.mem_cons_self
    rw [ite_eq_right (Ne.symm cx)]
    exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (ih my (by
      simpa [names,List.idxOf_cons,cx] using eq')))

private theorem collision (d : Displays F m s) (r : Regular F)
    (np : ∀ x ∈ F.points, T F x ≠ B F x)
    (u : (a,b) ∈ endpoints (gaps m F.root s.1))
    (v : (a,b) ∈ endpoints (gaps m F.root s.2)) : False := by
  have t : (a,b) ∈ endpoints F.top :=
    (d.top.map (fun p : Arc => (p.1,p.2.1))).mem_iff.mp u
  have l : (a,b) ∈ endpoints F.bottom :=
    (d.bottom.map (fun p : Arc => (p.1,p.2.1))).mem_iff.mp v
  have k := d.gap_perfect r false
  exact np a (k.support.mem_iff.mp (List.mem_map_of_mem (f := Prod.fst) t))
    ((k.get t).trans ((d.gap_perfect r true).get l).symm)

private theorem pos_eq (p : ¬Neg s x) : signAt s.1 x = signAt s.2 x := by
  simpa [Select.Neg,Negative.negative,forget,strip] using p

private theorem neg_eq (p : Neg s x) : signAt s.2 x = !signAt s.1 x := by
  have h : signAt s.1 x ≠ signAt s.2 x := by
    simpa [Select.Neg,Negative.negative,forget,strip] using p
  cases e : signAt s.1 x <;> cases f : signAt s.2 x <;> simp_all

private theorem head (m : Place) (z : Point) (u : Row) (ne : names u ≠ []) :
    m ((names u).headD 0) (signAt u ((names u).headD 0)) = initial m z u := by
  cases u with
  | nil => contradiction
  | cons c u => simp [names,signAt_cons,initial,entry]

theorem reduced_of_nonparallel (d : Displays F m s) (r : Regular F) (v : Proper s)
    (np : ∀ x ∈ F.points, T F x ≠ B F x) (hx : ¬Neg s (X s)) (hy : ¬Neg s (Y s)) :
    Reduced s := by
  constructor
  · rintro x y ⟨ox,oy,up,h⟩
    have top := gap_next (x := x) m F.root oy.1 up
    rcases h with ⟨a,b,dn⟩ | ⟨a,b,dn⟩
    · rw [pos_eq a,pos_eq b] at top
      exact collision d r np top (gap_next m F.root (v.1.2.mem_iff.mp oy.1) dn)
    · have bot := gap_next (x := y) m F.root (v.1.2.mem_iff.mp ox.1) dn
      rw [neg_eq a,neg_eq b,Bool.not_not] at bot
      have perfect := d.gap_perfect r true
      have perm := d.bottom.map (fun p : Arc => (p.1,p.2.1))
      exact collision d r np top (perm.mem_iff.mpr (perfect.paired (perm.mem_iff.mp bot)).2)
  · rintro x ⟨_,a,up,dn⟩
    have top := gap_next (x := x) m F.root (y_mem v) up
    have bot := gap_next (x := x) m F.root (v.1.2.mem_iff.mp (x_mem v)) dn
    obtain ⟨_,_,e,f,_⟩ := heads v
    have meet : m (Y s) (signAt s.2 (Y s)) = m (X s) (signAt s.1 (X s)) :=
      (head m F.root s.2 (by rw [f]; simp)).trans (d.meet.symm.trans
        (head m F.root s.1 (by rw [e]; simp)).symm)
    rw [pos_eq a,pos_eq hy,meet,pos_eq hx] at top
    exact collision d r np top bot

end Qwe.Rauzy.Near
