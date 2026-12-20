import Qwe.PromoteEmb

/-! When the gaps are expanded, each retained occurrence keeps its
sign. Filtering by the original names reconstructs the original
orders, hence comparisons with either head are reflected as well. -/
namespace Qwe.Rauzy.Promote
open Select

variable {s t : State} {d : Expansion} {e : Nat}

private theorem old_sign {r : Row} {i : Nat} (nd : (names r).Nodup)
    (nd' : (names (expandRow d r)).Nodup) (m : i ∈ names r) :
    signAt (expandRow d r) i = signAt r i := by
  obtain ⟨x,mx,rfl⟩ := List.mem_map.mp m
  have hit : Cell.mk x.name x.sign (d.fill x.gap).first ∈ expandRow d r :=
    List.mem_flatMap.mpr ⟨x,mx,List.mem_cons_self⟩
  exact (signAt_mem nd' hit).trans (signAt_mem nd mx).symm

private theorem old_order {r : Row} {i j : Nat} (nd : (names (expandRow d r)).Nodup)
    (mi : i ∈ names r) (mj : j ∈ names r) :
    (names (expandRow d r)).idxOf i < (names (expandRow d r)).idxOf j ↔
      (names r).idxOf i < (names r).idxOf j := by
  have h := filter_lt (k := fun x => decide (x ∈ names r)) (i := i) (j := j)
    (decide_eq_true mi) (decide_eq_true mj) (names (expandRow d r))
  rw [Lift.retain_filter nd .rfl] at h
  exact h.symm

theorem Emb.expand (v : Proper s) (big : Valid (expandState d s)) :
    Emb s (expandState d s) id := by
  have hd (r : Row) : (names (expandRow d r)).headD 0 = (names r).headD 0 := by
    cases r <;> rfl
  have right := big.2.nodup big.1
  refine ⟨fun _ _ e => e,fun m => names_expandRow d s.1 m,hd s.1,hd s.2,?_,
    fun m n => old_order big.1 m n,
    fun m n => old_order right (v.1.2.mem_iff.mp m) (v.1.2.mem_iff.mp n)⟩
  intro i m
  have top := old_sign (d := d) v.1.1 big.1 m
  have bot := old_sign (d := d) (v.1.2.nodup v.1.1) right (v.1.2.mem_iff.mp m)
  simp only [Select.Neg,Negative.negative,forget,strip,expandState,id,top,bot]

theorem Emb.pull_arm (h : Emb s t id) (v : Proper s) (m : Mem s e) (a : Arm t e) :
    Arm s e := by
  have x : X t = X s := h.x
  have y : Y t = Y s := h.y
  have up : U t e < U t (Y s) ↔ Left s e := h.u m (y_mem v)
  have dn : V t e < V t (X s) ↔ Right s e := h.v m (x_mem v)
  simp only [Arm,Other,Left,Right,x,y,up,dn] at a
  exact ⟨⟨m,a.1.2⟩,a.2⟩

end Qwe.Rauzy.Promote
