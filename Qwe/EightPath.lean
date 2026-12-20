import Qwe.PaperEightChecked
import Qwe.PaperEightLink
import Qwe.EightBridge

/-! Finite check 23(4). A spanning tree of common lifts joins
the displays through the incoming and outgoing pairs. The simpler
pair-only route below is retained as an independent result. -/
namespace Qwe.Rauzy.EightPairs
open Diagram Seven Parity
variable {F : Frame} {m n : Place} {s t : State} {e f : Pair}
  {k j : Nat} {p : Nat → Point} {l r : Tag}

private theorem retained_prefix (f : Nat → Bool) (u : List Nat) (j : Nat) :
    (u.filter f).take ((u.take j).filter f).length = (u.take j).filter f := by
  have e : u.filter f = (u.take j).filter f ++ (u.drop j).filter f := by
    rw [←List.filter_append,List.take_append_drop]
  rw [e,List.take_left]

/-- A proper suffix with no retained names ends in the restored name. -/
private theorem omitted_last {u : Row} {i j : Nat} (nd : (names u).Nodup)
    (lt : j < u.length) (all : (names u).filter (· != i) ⊆ (names u).take j) :
    ∃ w x, u = w ++ [x] ∧ x.name = i := by
  have ne : u ≠ [] := by rintro rfl; simp at lt
  obtain ⟨w,x,eq⟩ : ∃ w x, u = w ++ [x] := ⟨_,_,(List.dropLast_concat_getLast ne).symm⟩
  refine ⟨w,x,eq,?_⟩
  have join : names u = names w ++ [x.name] := (congrArg names eq).trans (List.map_append ..)
  rw [join] at nd all
  rw [eq,List.length_append,List.length_cons,List.length_nil] at lt
  have le : j ≤ (names w).length := by simp only [names,List.length_map]; omega
  apply Classical.byContradiction
  intro diff
  have hit := all (a := x.name) (List.mem_filter.mpr ⟨List.mem_append_right _ List.mem_cons_self,
    by simp [diff]⟩)
  rw [List.take_append_of_le_length le] at hit
  exact (List.nodup_append.mp nd).2.2 _ (List.mem_of_mem_take hit) _ List.mem_cons_self rfl

/-- Appendix A.2. In any state over the indicated seven-name base,
a proper common suffix could contain only the restored name. Its two
ends would therefore be precisely the forbidden pair of neighbours
of the root. -/
theorem Coordinates.restored_irred (coord : Coordinates F 8 k p)
    (reg : Regular F) (lo : 2 ≤ k) (hi : k ≤ 8) (ae : Admissible k e)
    (a : Has F p e s) (v : Valid s) (ds : Distinct s) : Irred s := by
  obtain ⟨m,i,b,d,o,q,x,y⟩ := a
  intro j pos lt common
  let f := fun a : Nat => a != i
  let h := ((names s.1).take j).filter f
  have keep : 0 < h.length := by
    apply List.length_pos_iff.mpr
    apply List.ne_nil_of_mem (a := Select.X s)
    apply List.mem_filter.mpr
    obtain ⟨u,_,us,_,top,_,_⟩ := ds
    change names s.1 = u :: us at top
    exact ⟨by obtain _|j := j; contradiction; rw [Select.X,top,List.take_succ_cons]; exact List.mem_cons_self,
      by simp [f,Ne.symm o.2.1]⟩
  have top : names (eraseOne s i).1 = (names s.1).filter f := by
    simp [eraseOne,restrictTo,names,List.filter_map,f,Function.comp_def]
  have bot : names (eraseOne s i).2 = (names s.2).filter f := by
    simp [eraseOne,restrictTo,names,List.filter_map,f,Function.comp_def]
  have both := common.filter f
  have pre : ((names (eraseOne s i).1).take h.length).Perm
      ((names (eraseOne s i).2).take h.length) := by
    unfold h
    rw [top,bot,retained_prefix,both.length_eq,retained_prefix]
    exact both
  have full : (names (eraseOne s i).1).length ≤ h.length := by
    simpa [names] using (Nat.le_of_not_gt (fun l => q.1.2.2 h.length keep l pre))
  have topfull : (names s.1).filter f ⊆ (names s.1).take j := by
    have eq := List.take_of_length_le full
    rw [top] at eq
    unfold h at eq
    rw [retained_prefix] at eq
    rw [←eq]
    exact fun _ hit => (List.mem_filter.mp hit).1
  have botfull : (names s.2).filter f ⊆ (names s.2).take j := by
    intro z hz
    obtain ⟨m,kp⟩ := List.mem_filter.mp hz
    exact common.mem_iff.mp (topfull (List.mem_filter.mpr ⟨v.2.mem_iff.mpr m,kp⟩))
  obtain ⟨u,g,uend,gu⟩ := omitted_last v.1 lt topfull
  have len : s.1.length = s.2.length := by simpa [names] using v.2.length_eq
  obtain ⟨w,l,wend,lw⟩ := omitted_last (v.2.nodup v.1) (len ▸ lt) botfull
  have tu : Diagram.T F F.root = m i (!g.sign) := by
    rw [←gu]; exact exit_root (w := u) d reg false uend
  have bw : Diagram.B F F.root = m i (!l.sign) := by
    rw [←lw]; exact exit_root (w := w) d reg true wend
  have h1 : p 1 = m i (!g.sign) := by
    rw [←tu,←coord.root,coord.top 0 (by decide)]; rfl
  have h2 : p (2*k-1) = m i (!l.sign) := by
    rw [←bw,←coord.root,coord.bottom 0 (by decide)]; rfl
  obtain ⟨_,less,small,bad,_⟩ := ae
  have same {a : Bool} {j : Nat} (lt : j < 2*8) (eq : p j = m i a) : j = e.1 ∨ j = e.2 := by
    by_cases yes : a = b
    · subst a
      exact .inl ((coord.inj reg lt (by omega)).mp (eq.trans x))
    have no : a = !b := by cases a <;> cases b <;> first | rfl | exact False.elim (yes rfl)
    subst a
    exact .inr ((coord.inj reg lt small).mp (eq.trans y))
  have first := same (by decide : 1 < 2*8) h1
  have second := same (by omega : 2*k-1 < 2*8) h2
  apply bad
  exact Prod.ext (show e.1 = 1 by omega) (show e.2 = 2*k-1 by omega)

theorem Has.display (a : Has F p e s) : ∃ m, Displays F m s := by
  obtain ⟨m,_,_,d,_⟩ := a
  exact ⟨m,d⟩

theorem Has.pair {g : Pair} (a : Has F p e s) (b : Has F p g t) (reg : Regular F)
    (v : Proper s) (w : Proper t) (sl : Parity.Stable l) (sr : Parity.Stable r)
    (ns : Parity.Unique l r s) : PairOn l r s t := by
  obtain ⟨_,ds⟩ := a.display
  obtain ⟨_,dt⟩ := b.display
  exact Shared.pair ⟨_,_,_,reg,ds,dt⟩ v w sl sr ns

/-- Independent pair-only route, unused by the common-lift argument. -/
theorem Chain.travel (route : Chain k (Admissible k) e f j) (coord : Coordinates F 8 k p)
    (reg : Regular F) (lo : 2 ≤ k) (hi : k ≤ 8) (a : Has F p e s) (v : Proper s)
    (sl : Parity.Stable l) (sr : Parity.Stable r) (ns : Parity.Unique l r s) :
    ∃ u, Proper u ∧ Has F p f u ∧ Cost (j * SmallSize.bound 7) s u ∧
      Cost (j * SmallSize.bound 7) u s := by
  induction route generalizing s with
  | nil _ =>
    rw [Nat.zero_mul]
    exact ⟨_,v,a,(Equivalent.refl _).cost,(Equivalent.refl _).cost⟩
  | cons first step rest ih =>
    obtain ⟨_,d⟩ := a.display
    obtain ⟨w,vw,left,right,h⟩ := coord.bridge reg lo hi first rest.start step d sl sr ns
    have both := a.pair left reg v vw sl sr ns
    obtain ⟨toW,fromW⟩ := (Port.iff a left both reg).mp h
    obtain ⟨u,vu,b,toU,fromU⟩ := ih right vw both.right
    rw [Nat.succ_mul]
    exact ⟨u,vu,b,by rw [Nat.add_comm]; exact toW.trans toU,fromU.trans fromW⟩

/-- One entry move and at most eight tree moves on either side. -/
def exchangeCost := 17 * SmallSize.bound 7
def joinCost := exchangeCost + SmallSize.bound 7

theorem Coordinates.exchange (coord : Coordinates F 8 k p)
    (reg : Regular F) (lo : 2 ≤ k) (hi : k ≤ 8)
    (ae : Admissible k e) (af : Admissible k f) (a : Has F p e s) (v : Valid s) (ds : Distinct s)
    (sl : Parity.Stable l) (sr : Parity.Stable r) (ns : Parity.Unique l r s) :
    ∃ u, Proper u ∧ Has F p f u ∧ Cost exchangeCost s u ∧ Cost exchangeCost u s :=
  Panel.exchange coord reg lo hi ae af a ⟨v,ds,coord.restored_irred reg lo hi ae a v ds⟩ sl sr ns

theorem Coordinates.link (coord : Coordinates F 8 k p)
    (reg : Regular F) (lo : 2 ≤ k) (hi : k ≤ 8)
    (ae : Admissible k e) (af : Admissible k f) (a : Has F p e s) (b : Has F p f t)
    (c : PairOn l r s t) (eq : I l r s = I l r t) : Cost joinCost s t := by
  obtain ⟨u,vu,h,go,_⟩ := coord.exchange reg lo hi ae af a c.first.1 c.first.2.1 c.stable c.stable' c.left
  have zero := (Equivalent.refl t).cost
  exact go.trans (Port.connect h b (c.follow vu c.second go zero) reg (c.agree eq go zero))

theorem Coordinates.iff (coord : Coordinates F 8 k p)
    (reg : Regular F) (lo : 2 ≤ k) (hi : k ≤ 8)
    (ae : Admissible k e) (af : Admissible k f) (a : Has F p e s) (b : Has F p f t)
    (c : PairOn l r s t) : I l r s = I l r t ↔ Cost joinCost s t ∧ Cost joinCost t s :=
  ⟨fun h => ⟨coord.link reg lo hi ae af a b c h,
    coord.link reg lo hi af ae b a c.symm h.symm⟩,
    fun h => h.1.interleaved c.first.1 c.stable c.stable' c.left⟩

end Qwe.Rauzy.EightPairs
