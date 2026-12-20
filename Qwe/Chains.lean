import Qwe.RauzyCore

import Qwe.SelectGraphArms

/-! Irreducibility for chains of private names (§13.1).

Each inversion between two contracted names yields a complete bipartite
graph between their chains. These edges already connect the expanded
graph, independently of either order within a chain. -/
namespace Qwe.Rauzy.Chains

abbrev Table := Nat → List Nat
abbrev Reader := Cell → Row

variable {s t : State} {u v : Row} {F : Table} {f g : Reader}
  {x y : Cell} {p q : List Nat} {k : Nat}

def Reads (F : Table) (f : Reader) (u : Row) : Prop :=
  ∀ x ∈ u, (names (f x)).Perm (F x.name)

structure Private (F : Table) (p : List Nat) : Prop where
  nonempty : ∀ i ∈ p, F i ≠ []
  unique : (p.flatMap F).Nodup

def expand (s : State) (f g : Reader) : State := (s.1.flatMap f, s.2.flatMap g)

structure Model (s : State) (F : Table) (f g : Reader) : Prop where
  privateNames : Private F (names s.1)
  top : Reads F f s.1
  bottom : Reads F g s.2

theorem Private.perm (h : Private F p) (e : p.Perm q) : Private F q :=
  ⟨fun i m => h.nonempty i (e.mem_iff.mpr m),(e.flatMap_right F).nodup h.unique⟩

theorem Private.separate (h : Private F p) {i j a : Nat}
    (hi : i ∈ p) (hj : j ∈ p) (hx : a ∈ F i) (hy : a ∈ F j) : i = j := by
  induction p with
  | nil => contradiction
  | cons b l ih =>
    have nd := h.unique
    rw [List.flatMap_cons,List.nodup_append] at nd
    have sep : ∀ k ∈ l, a ∈ F b → a ∈ F k → False :=
      fun k e v w => nd.2.2 a v a (List.mem_flatMap.mpr ⟨k,e,w⟩) rfl
    rcases List.mem_cons.mp hi with ei|hi' <;> rcases List.mem_cons.mp hj with ej|hj'
    · exact ei.trans ej.symm
    · exact False.elim (sep _ hj' (ei ▸ hx) hy)
    · exact False.elim (sep _ hi' (ej ▸ hy) hx)
    · exact ih ⟨fun _ e => h.nonempty _ (List.mem_cons_of_mem _ e),nd.2.1⟩ hi' hj'

theorem Reads.mono (h : Reads F f u) (sub : v ⊆ u) : Reads F f v :=
  fun x hx => h x (sub hx)

theorem Reads.perm (h : Reads F f u) : (names (u.flatMap f)).Perm ((names u).flatMap F) := by
  induction u with
  | nil => exact .nil
  | cons x u ih =>
    have p := (h x List.mem_cons_self).append (ih (h.mono (fun _ m => List.mem_cons_of_mem _ m)))
    simpa only [names,List.flatMap_cons,List.map_cons,List.map_append] using p

theorem Model.valid (h : Model s F f g) (v : Valid s) : Valid (expand s f g) :=
  ⟨h.top.perm.symm.nodup h.privateNames.unique,
    h.top.perm.trans ((v.2.flatMap_right F).trans h.bottom.perm.symm)⟩

private theorem nonempty_head (d : Distinct s) :
    ∃ x u y v, s = (x::u,y::v) ∧ x.name ≠ y.name := by
  obtain ⟨a,b,u,v,e,f,n⟩ := d
  rcases s with ⟨_ | ⟨x,w⟩,_ | ⟨y,z⟩⟩ <;>
    simp only [forget,strip,names,List.map_nil,List.map_cons,List.cons.injEq] at e f
  · cases e
  · cases e
  · cases f
  · exact ⟨x,w,y,z,rfl,fun h => n (e.1.symm.trans (h.trans f.1))⟩

private theorem nonempty_block (h : Reads F f u) (ok : Private F (names u))
    (m : x ∈ u) : names (f x) ≠ [] := by
  intro e
  have size := (h x m).length_eq
  rw [e] at size
  exact ok.nonempty _ (List.mem_map_of_mem m) (List.eq_nil_of_length_eq_zero size.symm)

theorem Model.distinct (h : Model s F f g) (v : Valid s) (d : Distinct s) :
    Distinct (expand s f g) := by
  obtain ⟨x,r,y,z,rfl,ne⟩ := nonempty_head d
  have hx := nonempty_block h.top h.privateNames (x := x) (List.mem_cons_self ..)
  have hy := nonempty_block h.bottom (h.privateNames.perm v.2) (x := y) (List.mem_cons_self ..)
  cases ex : names (f x) with
  | nil => contradiction
  | cons a as =>
    cases ey : names (g y) with
    | nil => contradiction
    | cons b bs =>
      have ma := h.top x List.mem_cons_self
      have mb := h.bottom y List.mem_cons_self
      rw [ex] at ma
      rw [ey] at mb
      refine ⟨a,b,as ++ names (r.flatMap f),bs ++ names (z.flatMap g),?_,?_,?_⟩
      · change names ((x::r).flatMap f) = _
        rw [List.flatMap_cons,show names (f x ++ r.flatMap f) =
            names (f x) ++ names (r.flatMap f) by simp [names],ex]; rfl
      · change names ((y::z).flatMap g) = _
        rw [List.flatMap_cons,show names (g y ++ z.flatMap g) =
            names (g y) ++ names (z.flatMap g) by simp [names],ey]; rfl
      · intro eq
        subst b
        exact ne (h.privateNames.separate List.mem_cons_self
          (v.2.mem_iff.mpr List.mem_cons_self)
          (ma.mem_iff.mp List.mem_cons_self) (mb.mem_iff.mp List.mem_cons_self))

private theorem output (f : Reader) (u : Row) :
    names (u.flatMap f) = u.flatMap (fun c => names (f c)) := by simp [names,List.map_flatMap]

private theorem outCons (f : Reader) (x : Cell) (u : Row) :
    names ((x::u).flatMap f) = names (f x) ++ names (u.flatMap f) := by
  simp [names]

open Select

variable {i j a b : Nat}

/-- Every element of an earlier chain precedes every element of a
later chain, in either reading. -/
theorem Reads.block_order (h : Reads F f u) (ok : Private F (names u))
    (mi : i ∈ names u) (mj : j ∈ names u) (diff : i ≠ j)
    (ma : a ∈ F i) (mb : b ∈ F j) :
    (names (u.flatMap f)).idxOf a < (names (u.flatMap f)).idxOf b ↔
      (names u).idxOf i < (names u).idxOf j := by
  induction u with
  | nil => contradiction
  | cons c u ih =>
    have hr : Reads F f u := h.mono (fun _ m => List.mem_cons_of_mem _ m)
    have rest : Private F (names u) :=
      ⟨fun l m => ok.nonempty l (List.mem_cons_of_mem _ m),
       (List.nodup_append.mp (show (F c.name ++ (names u).flatMap F).Nodup from ok.unique)).2.1⟩
    have same := h c List.mem_cons_self
    have left : a ∈ names (f c) ↔ c.name = i :=
      ⟨fun m => ok.separate List.mem_cons_self mi (same.mem_iff.mp m) ma,
        fun e => same.mem_iff.mpr (e.symm ▸ ma)⟩
    have right : b ∈ names (f c) ↔ c.name = j :=
      ⟨fun m => ok.separate List.mem_cons_self mj (same.mem_iff.mp m) mb,
        fun e => same.mem_iff.mpr (e.symm ▸ mb)⟩
    rw [outCons,List.idxOf_append,List.idxOf_append,
        show names (c::u) = c.name :: names u from rfl]
    by_cases ci : c.name = i
    · have bound := List.idxOf_lt_length_of_mem (left.mpr ci)
      simp only [left,right,ci,↓reduceIte,diff,List.idxOf_cons_self,List.idxOf_cons,
        beq_iff_eq]
      omega
    by_cases cj : c.name = j
    · have bound := List.idxOf_lt_length_of_mem (right.mpr cj)
      simp only [left,right,cj,↓reduceIte,Ne.symm diff,List.idxOf_cons_self,
        List.idxOf_cons,beq_iff_eq]
      omega
    have tail := ih hr rest ((List.mem_cons.mp mi).resolve_left (Ne.symm ci))
      ((List.mem_cons.mp mj).resolve_left (Ne.symm cj))
    simp [left,right,ci,cj,List.idxOf_cons,tail]

theorem Model.bipartite (h : Model s F f g) (v : Valid s)
    (mi : Mem s i) (mj : Mem s j) (edge : Edge s i j)
    (ma : a ∈ F i) (mb : b ∈ F j) : Edge (expand s f g) a b := by
  have diff : i ≠ j := by rintro rfl; exact edge (by simp)
  unfold Edge U V expand
  dsimp only
  rw [h.top.block_order h.privateNames mi mj diff ma mb,
      h.bottom.block_order (h.privateNames.perm v.2) (v.2.mem_iff.mp mi)
        (v.2.mem_iff.mp mj) diff ma mb]
  exact edge

private theorem Model.start (h : Model s F f g) (d : Distinct s) :
    X (expand s f g) ∈ F (X s) := by
  obtain ⟨x,u,y,w,rfl,_⟩ := nonempty_head d
  have first := h.top x List.mem_cons_self
  have ne := nonempty_block h.top h.privateNames (x := x) List.mem_cons_self
  apply first.mem_iff.mp
  change (names ((x::u).flatMap f)).headD 0 ∈ _
  rw [outCons]
  cases e : names (f x) with
  | nil => exact False.elim (ne e)
  | cons => exact List.mem_cons_self

/-- Begin with the expanded top head. Its edges to the other head
chain cover that chain, and crossing back covers the first chain.
Connectivity of the contracted inversion graph then suffices. -/
theorem Model.connected (h : Model s F f g) (pr : Proper s) :
    Connected (expand s f g) := by
  intro P first closed a ha
  have mem : ∀ {i x}, Mem s i → x ∈ F i → Mem (expand s f g) x :=
    fun mi mx => h.top.perm.mem_iff.mpr (List.mem_flatMap.mpr ⟨_,mi,mx⟩)
  let all := fun i => ∀ x ∈ F i, P x
  have pass : ∀ {i j x}, Mem s i → Mem s j → Edge s i j →
      x ∈ F i → P x → all j := by
    intro i j x mi mj e mx px y my
    exact closed (mem mi mx) (mem mj my) (h.bipartite pr.1 mi mj e mx my) px
  have extend : ∀ {i j}, Mem s i → Mem s j → Edge s i j → all i → all j := by
    intro i j mi mj e t
    obtain ⟨x,mx⟩ := List.exists_mem_of_ne_nil _ (h.privateNames.nonempty i mi)
    exact pass mi mj e mx (t x mx)
  have y := pass (x_mem pr) (y_mem pr) (heads_edge pr) (h.start pr.2.1) first
  have back : Edge s (Y s) (X s) := by
    have diff := v_ne pr (x_mem pr) (y_mem pr) (xy pr)
    have := u_zero pr
    have := v_zero pr
    unfold Edge
    omega
  have x := extend (y_mem pr) (x_mem pr) back y
  obtain ⟨i,mi,ma⟩ := List.mem_flatMap.mp (h.top.perm.mem_iff.mp ha)
  exact Select.connected pr all x extend i mi a ma

theorem Model.irred (h : Model s F f g) (v : Valid s) (d : Distinct s) (ir : Irred s) :
    Irred (expand s f g) :=
  (h.connected ⟨v,d,ir⟩).irred (h.valid v)

private theorem prefix_eq (f : Reader) (u : Row) (k : Nat) :
    (names (u.flatMap f)).take (names ((u.take k).flatMap f)).length =
      names ((u.take k).flatMap f) := by
  have eq : names (u.flatMap f) =
      names ((u.take k).flatMap f) ++ names ((u.drop k).flatMap f) := by
    rw [names,names,names,←List.map_append,←List.flatMap_append,List.take_append_drop]
  exact (congrArg (List.take _) eq).trans List.take_left

private theorem chain_len (h : Reads F f u) (ok : Private F (names u)) :
    u.length ≤ (names (u.flatMap f)).length := by
  induction u with
  | nil => exact Nat.le_refl _
  | cons x u ih =>
    have pos := List.length_pos_iff.mpr
      (nonempty_block h ok (x := x) List.mem_cons_self)
    have hr : Reads F f u := h.mono (fun _ m => List.mem_cons_of_mem _ m)
    have or : Private F (names u) :=
      ⟨fun i m => ok.nonempty i (List.mem_cons_of_mem _ m),
       (List.nodup_append.mp (show (F x.name ++ (names u).flatMap F).Nodup from ok.unique)).2.1⟩
    have le := ih hr or
    rw [outCons,List.length_append,List.length_cons]
    omega

theorem Model.contract_irred (h : Model s F f g) (ir : Irred (expand s f g)) :
    Irred s := by
  intro k pos le old
  have pu : (names ((s.1.take k).flatMap f)).Perm ((names (s.1.take k)).flatMap F) :=
    (h.top.mono (List.take_subset ..)).perm
  have pv := (h.bottom.mono (List.take_subset k s.2)).perm
  have same : (names (s.1.take k)).Perm (names (s.2.take k)) := by
    simpa only [names,List.map_take] using old
  have out := pu.trans ((same.flatMap_right F).trans pv.symm)
  let j := (names ((s.1.take k).flatMap f)).length
  have head : 0 < j := by
    have hj := chain_len (h.top.mono (List.take_subset k s.1))
    have nd := h.privateNames.unique
    have all : names s.1 = names (s.1.take k) ++ names (s.1.drop k) := by
      simp only [names,←List.map_append,List.take_append_drop]
    rw [all,List.flatMap_append,List.nodup_append] at nd
    have val := hj ⟨fun i hi => h.privateNames.nonempty i (by rw [all]; exact List.mem_append_left _ hi),nd.1⟩
    rw [List.length_take] at val
    unfold j
    omega
  have tail : j < (s.1.flatMap f).length := by
    have hj := chain_len (h.top.mono (List.drop_subset k s.1))
    have nd := h.privateNames.unique
    have all : names s.1 = names (s.1.take k) ++ names (s.1.drop k) := by
      simp only [names,←List.map_append,List.take_append_drop]
    rw [all,List.flatMap_append,List.nodup_append] at nd
    have val := hj ⟨fun i hi => h.privateNames.nonempty i (by rw [all]; exact List.mem_append_right _ hi),nd.2.1⟩
    rw [List.length_drop,names,List.length_map] at val
    have eq : (s.1.take k).flatMap f ++ (s.1.drop k).flatMap f = s.1.flatMap f := by
      rw [←List.flatMap_append,List.take_append_drop]
    unfold j
    rw [names,List.length_map,←eq,List.length_append]
    omega
  apply ir j head tail
  change ((names (s.1.flatMap f)).take j).Perm ((names (s.2.flatMap g)).take j)
  unfold j
  rwa [prefix_eq,out.length_eq,prefix_eq]

theorem Model.irred_iff (h : Model s F f g) (v : Valid s) (d : Distinct s) :
    Irred (expand s f g) ↔ Irred s :=
  ⟨h.contract_irred,h.irred v d⟩

end Qwe.Rauzy.Chains
