import Qwe.PromoteEmb
import Qwe.ChainsEquiv

/-! Recognition of the four-letter projection. The blank pair is
reconstructed from its two lists of names and its relative signs.
Singleton chains implement the signed renaming of the standard pair. -/
namespace Qwe.Rauzy.Promote
open Select Chains

variable {s : State} {i j : Nat}

private theorem order4 {r : List Nat} {a b c d : Nat} (le : r.length ≤ 4)
    (m : d ∈ r) (ab : r.idxOf a < r.idxOf b) (bc : r.idxOf b < r.idxOf c)
    (cd : r.idxOf c < r.idxOf d) : r = [a,b,c,d] := by
  have lt := List.idxOf_lt_length_of_mem m
  have at_idx (z k : Nat) (e : r.idxOf z = k) (h : k < r.length) : r[k] = z := by
    subst k
    exact List.getElem_idxOf h
  apply List.ext_getElem (by simp; omega)
  intro n h _
  have : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 := by omega
  rcases this with rfl | rfl | rfl | rfl
  · exact at_idx a 0 (by omega) h
  · exact at_idx b 1 (by omega) h
  · exact at_idx c 2 (by omega) h
  · exact at_idx d 3 (by omega) h

private theorem recover {r : Row} (nd : (names r).Nodup) :
    r.map blankCell = (names r).map (fun i => ⟨i,signAt r i,[]⟩) := by
  rw [names,List.map_map]
  apply List.map_congr_left
  intro c hc
  simp [blankCell,signAt_mem nd hc]

theorem Shape.bare (h : Shape s i j) (v : Proper s) (small : s.1.length ≤ 4) :
    Bare Marked.P s := by
  have upper : names s.1 = [X s,i,j,Y s] := by
    apply order4 (by simpa [names] using small) (y_mem v) _ h.up h.two.2.1
    have diff := u_ne h.one.1.1 (x_mem v) h.one.1.2.1
    change U s (X s) < U s i
    rw [u_zero v] at diff ⊢
    omega
  have lower : names s.2 = [Y s,i,j,X s] := by
    apply order4 (by rw [← v.1.2.length_eq]; simpa [names] using small)
      (v.1.2.mem_iff.mp (x_mem v)) _ h.down h.two.2.2
    have diff := v_ne v h.one.1.1 (y_mem v) h.one.1.2.2
    change V s (Y s) < V s i
    rw [v_zero v] at diff ⊢
    omega
  let f := fun n : Nat => match n with
    | 0 => X s
    | 1 => i
    | 2 => j
    | _ => Y s
  let D : Deck := ⟨fun _ => [],fun k => ⟨k,false,[]⟩⟩
  let E : Deck := ⟨fun _ => [],fun k => ⟨f k,signAt s.1 (f k),[]⟩⟩
  have a : D.expand Marked.P = blank Marked.P := rfl
  have b : E.expand Marked.P = blank s := by
    apply Prod.ext
    · exact ((recover v.1.1).trans (congrArg (List.map _) upper)).symm
    · have eq := (recover (v.1.2.nodup v.1.1)).trans (congrArg (List.map _) lower)
      have pos (x : Nat) (e : ¬ Neg s x) : signAt s.2 x = signAt s.1 x := by
        change ¬ (signAt s.1 x != signAt s.2 x) = true at e
        exact (by simpa using e : signAt s.1 x = signAt s.2 x).symm
      have neg (x : Nat) (e : Neg s x) : signAt s.2 x = !signAt s.1 x := by
        change (signAt s.1 x != signAt s.2 x) = true at e
        revert e
        cases signAt s.1 x <;> cases signAt s.2 x <;> decide
      simp only [List.map_cons,List.map_nil,pos _ h.first,pos _ h.second,neg _ h.minus,
        neg _ h.minus'] at eq
      exact eq.symm
  unfold Bare
  rw [←a,←b]
  refine Deck.equiv Marked.P_proper.1 (D.disjoint_of_expanded (s := Marked.P) ?_)
    (E.disjoint_of_expanded (s := Marked.P) ?_) ?_
  · rw [a]
    exact Marked.P_proper.1
  · rw [b,blank_valid]
    exact v.1
  · intro b x _
    rw [Deck.read_gaps,Deck.read_gaps]

private theorem fewer (v : Proper s) (l : List Nat) : Emb (cut s l) s id :=
  ⟨fun _ _ e => e,fun hi => ((mem_cut ..).mp hi).1,(cut_x v _).symm,(cut_y v _).symm,
    fun hi => (cut_neg v hi).symm,fun hi hj => (cut_u hi hj).symm,
    fun hi hj => (cut_v v hi hj).symm⟩

theorem visible_of_base (v : Proper s) (h : Base s) : VisibleP s := by
  obtain ⟨i,j,p⟩ := h
  have inside : ∀ x ∈ [i,j], Inside s x := by simp [inside_both p.one,inside_both p.two]
  have good : Proper (cut s [i,j]) :=
    ⟨cut_valid v _,cut_distinct v _,inner_irred v inside⟩
  have q := (fewer v [i,j]).pull good p
    ((mem_cut ..).mpr ⟨p.one.1.1,by simp [kept]⟩) ((mem_cut ..).mpr ⟨p.two.1.1,by simp [kept]⟩)
  exact ⟨_,(ready v [i,j]).1,(ready v [i,j]).2,q.bare good (cut_le v [i,j])⟩

private theorem restrict_cut {k : Nat → Bool} (v : Proper s)
    (top : Plus.Ready k s.1) (bottom : Plus.Ready k s.2) :
    restrictTo k s = cut s ((names s.1).filter k) := by
  have head (r : Row) (h : Plus.Ready k r) : k ((names r).headD 0) = true := by
    obtain ⟨x,w,rfl,a⟩ := h
    exact a
  have x : k (X s) = true := head _ top
  have y : k (Y s) = true := head _ bottom
  have agree (i : Nat) (hi : i ∈ names s.1) :
      k i = keep s ((names s.1).filter k) i := by
    apply Bool.eq_iff_iff.mpr
    simp only [keep,decide_eq_true_eq,kept,List.mem_cons,List.mem_filter]
    constructor
    · exact fun h => .inr (.inr ⟨hi,h⟩)
    · rintro (rfl | rfl | h)
      · exact x
      · exact y
      · exact h.2
  apply Prod.ext
  · exact List.filter_congr (fun _ m => agree _ (List.mem_map_of_mem m))
  · exact List.filter_congr (fun _ m => agree _ (v.1.2.mem_iff.mpr (List.mem_map_of_mem m)))

theorem base_of_visible (v : Proper s) (h : VisibleP s) : Base s := by
  obtain ⟨k,top,bottom,e⟩ := h
  rw [restrict_cut v top bottom] at e
  obtain ⟨f,num⟩ := Numbering.of_bare Marked.P_proper.1 e
  have emb := (Emb.numbered num Marked.P_proper).trans (fewer v _)
  have standard : Shape Marked.P 1 2 := by
    constructor <;> simp only [Both,Other,Left,Right,Mem,X,Y,U,V,Select.Neg] <;> decide
  exact ⟨_,_,emb.shape Marked.P_proper standard⟩

end Qwe.Rauzy.Promote
