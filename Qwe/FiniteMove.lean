import Qwe.FiniteRows
import Qwe.FiniteNormalize

/-! One literal substitution in the finite checker realizes a signed
Rauzy move, followed by normalization of the top row. -/
namespace Qwe.Rauzy.Finite

def step (s : State) (b : Bool) : Act := (b,event s b)

variable {x y : Int} {xs ys u v : Local.Row}

private theorem unaffected (h : x.natAbs ∉ u.map Int.natAbs) :
    u.flatMap (Local.replace x y) = u := by
  induction u with
  | nil => rfl
  | cons z u ih =>
    simp only [List.map_cons,List.mem_cons,not_or] at h
    have d := mt Int.natAbs_eq_natAbs_iff.mpr (Ne.symm h.1)
    simp [Local.replace,(not_or.mp d).1,(not_or.mp d).2,ih h.2]

private theorem flip (h : x ≠ 0) :
    cell (-x) = ⟨(cell x).name,!(cell x).sign,[]⟩ := by
  by_cases neg : x < 0
  · simp [cell,neg,show ¬0 < x by omega]
  · simp [cell,neg,show 0 < x by omega]

private theorem win (ok : Valid (pair (x::xs) (y::ys))) (ne : x.natAbs ≠ y.natAbs)
    (nx : x ≠ 0) (ny : y ≠ 0) :
    (x::xs).flatMap (Local.replace x y) = y::x::xs ∧
    ∃ z, (y::ys).flatMap (Local.replace x y) = y::z ∧
      Win ((x::xs).map cell) ((y::ys).map cell) (z.map cell) := by
  simp only [Valid,pair,row_names] at ok
  simp only [List.map_cons] at ok
  obtain ⟨nd,perm⟩ := ok
  have untouched := unaffected (y := y) (List.nodup_cons.mp nd).1
  refine ⟨by rw [List.flatMap_cons,untouched]; simp [Local.replace],?_⟩
  have h := perm.mem_iff.mp (show x.natAbs ∈ x.natAbs :: xs.map Int.natAbs from List.mem_cons_self)
  obtain ⟨z,m,eq⟩ := List.mem_map.mp ((List.mem_cons.mp h).resolve_left ne)
  obtain ⟨l,r,rfl⟩ := List.mem_iff_append.mp m
  have nodup := (List.nodup_cons.mp (perm.nodup nd)).2
  rw [List.map_append,List.map_cons,eq,List.nodup_append] at nodup
  have nl := unaffected (y := y) (u := l) (x := x)
    (fun hz => nodup.2.2 _ hz _ List.mem_cons_self rfl)
  have nr := unaffected (y := y) (List.nodup_cons.mp nodup.2.1).1
  have same := unaffected (y := y) (x := x) (u := [y]) (by simp [ne])
  change (Local.replace x y y ++ []) = [y] at same
  rw [List.append_nil] at same
  rw [List.flatMap_cons,same,List.flatMap_append,nl,List.flatMap_cons,nr]
  rcases Int.natAbs_eq_natAbs_iff.mp eq with rfl|rfl
  · refine ⟨l ++ y :: z :: r,by simp [Local.replace],?_⟩
    simp only [List.map_append,List.map_cons]
    exact .pos (x := cell z) (y := cell y) (u := l.map cell) ne
  · refine ⟨l ++ (-x) :: (-y) :: r,?_,?_⟩
    · have diff : -x ≠ x := by omega
      simp [Local.replace,diff]
    simp only [List.map_append,List.map_cons,flip nx,flip ny]
    exact .neg (x := cell x) (y := cell y) (u := l.map cell) ne

variable {p q : Local.Row} {b : Bool}

private theorem endpoint (ok : Valid (state p))
    (up : (names (state p).1).Perm (names (u.map cell)))
    (down : (names (state p).2).Perm (names (v.map cell)))
    (hq : Local.valid q = true) (eq : Local.normalize u v = q) :
    Equivalent (pair u v) (state q) ∧ Distinct (pair u v) := by
  have vt : Valid (pair u v) := ⟨up.nodup ok.1,up.symm.trans (ok.2.trans down)⟩
  have nonzero : ∀ x ∈ u, x ≠ 0 := by
    rintro x h rfl
    have mem : (0 : Int).natAbs ∈ u.map Int.natAbs := List.mem_map_of_mem h
    rw [←row_names] at mem
    have bad := up.mem_iff.mpr mem
    change 0 ∈ names ((Local.top p.length).map cell) at bad
    simp [Local.indices] at bad
  have e := norm vt nonzero
  rw [eq] at e
  exact ⟨e,e.symm.distinct (distinct hq)⟩

theorem turn (ok : Valid (state p)) (h : Local.move p b = some q) :
    ∃ t, Move (state p) (step (state p) b) t ∧ Equivalent t (state q) := by
  cases p with
  | nil => cases h
  | cons y ys =>
    have valid : Local.valid (y::ys) = true := by
      by_cases yes : Local.valid (y::ys) = true
      · exact yes
      · simp [Local.move,yes] at h
    have gt : 1 < y.natAbs := by
      simp [Local.valid,Local.firstName] at valid
      exact valid.1
    have ny : y ≠ 0 := by omega
    have ne : (1 : Int).natAbs ≠ y.natAbs := by omega
    obtain ⟨xs,etop⟩ : ∃ xs, Local.top (y::ys).length = 1::xs := by
      simp [Local.top,Local.indices,List.range_succ_eq_map]
    have vk := ok
    rw [state,etop] at vk
    cases b
    · obtain ⟨ht,z,hb,w⟩ := win vk ne (by decide) ny
      simp only [Local.move,valid,Bool.not_true,Bool.false_eq_true,↓reduceIte,etop,ht,hb] at h
      split at h
      · rename_i good
        have eq := Option.some.inj h
        have qok := (Bool.and_eq_true _ _).mp good |>.2
        have ep := endpoint (u := Local.top (y::ys).length) (v := z) ok .rfl w.order
          (q := q) (eq ▸ qok) (by rw [etop]; exact eq)
        refine ⟨_,⟨?_,rfl⟩,ep.1⟩
        change Turn (state (y::ys)) false _
        rw [state,etop] at ep ⊢
        exact .top w ep.2
      · contradiction
    · obtain ⟨hb,z,ht,w⟩ := win (x := y) (xs := ys) (y := 1) (ys := xs)
        ⟨vk.2.nodup vk.1,vk.2.symm⟩ ne.symm ny (by decide)
      simp only [Local.move,valid,Bool.not_true,Bool.false_eq_true,↓reduceIte,etop,ht,hb] at h
      split at h
      · rename_i good
        have eq := Option.some.inj h
        have qok := (Bool.and_eq_true _ _).mp good |>.2
        have up : (names (state (y::ys)).1).Perm (names (z.map cell)) := by
          rw [state,etop]
          exact w.order
        have ep := endpoint (u := z) (v := y::ys) ok up .rfl (q := q) (eq ▸ qok) eq
        refine ⟨_,⟨?_,rfl⟩,ep.1⟩
        change Turn (state (y::ys)) true _
        rw [state,etop]
        exact .bottom w ep.2
      · contradiction
end Qwe.Rauzy.Finite
