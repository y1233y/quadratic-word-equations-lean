import Qwe.EightFrame
import Qwe.InvColorFull

/-! Numbering a single alternating cycle. Follow the upper and lower
matchings in turn from the root. The first repeated point must be the
root, reached after an even number of steps. Connectivity then makes
the list before that return a numbering of the entire diagram. -/
namespace Qwe.Rauzy.EightPairs
open Diagram
variable {F : Frame} {s : State} {m : Place} {n : Nat}

private theorem root_mem (d : Displays F m s) (v : Proper s) : F.root ∈ F.points := by
  have ne : s.1 ≠ [] := by
    obtain ⟨_,_,_,_,h,_,_⟩ := v.2.1
    change names s.1 = _ at h
    intro e
    rw [e] at h
    contradiction
  exact ((auxiliary_support m F.root ne).trans (d.top.map Prod.fst)).mem_iff.mp
    List.mem_cons_self

private def step (F : Frame) (i : Nat) :=
  if i % 2 = 0 then Diagram.T F else Diagram.B F

private def visit (F : Frame) : Nat → Point
  | 0 => F.root
  | i+1 => step F i (visit F i)

private structure Matchings (F : Frame) : Prop where
  root : F.root ∈ F.points
  top : Perfect F.points (endpoints F.top)
  bottom : Perfect F.points (endpoints F.bottom)

private theorem Matchings.next (r : Matchings F) (i : Nat) {x : Point} (h : x ∈ F.points) :
    step F i x ∈ F.points ∧ step F i x ≠ x ∧ step F i (step F i x) = x := by
  unfold step
  split
  · exact r.top.closed h
  · exact r.bottom.closed h

private theorem Matchings.mem (r : Matchings F) (i : Nat) : visit F i ∈ F.points := by
  induction i with
  | zero => exact r.root
  | succ i ih => exact (r.next i ih).1

private theorem Matchings.back (r : Matchings F) (i : Nat) :
    step F i (visit F (i+1)) = visit F i :=
  (r.next i (r.mem i)).2.2

private def Simple (F : Frame) (n : Nat) :=
  ∀ i j, i < j → j < n → visit F i ≠ visit F j

private theorem Simple.nodup (h : Simple F n) : ((List.range n).map (visit F)).Nodup := by
  apply List.pairwise_iff_getElem.mpr
  intro i j hi hj lt
  rw [List.getElem_map,List.getElem_map,List.getElem_range,List.getElem_range]
  exact h i j lt (by simpa using hj)

private theorem first_hit (r : Matchings F) :
    ∃ n i, i < n ∧ visit F n = visit F i ∧ Simple F n := by
  let P := fun n => ∃ i < n, visit F n = visit F i
  have collision : ∃ n, P n := by
    apply Classical.byContradiction
    intro none
    have fresh : Simple F (F.points.length + 1) :=
      fun i j lt _ eq => none ⟨j,i,lt,eq.symm⟩
    have le := fresh.nodup.length_le_of_subset (l₂ := F.points) (by
      intro x hx
      obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
      exact r.mem i)
    simp at le
    omega
  obtain ⟨k,hk⟩ := collision
  induction k using Nat.strongRecOn with
  | ind k ih =>
    by_cases prev : ∃ j < k, P j
    · obtain ⟨j,lt,hj⟩ := prev
      exact ih j lt hj
    obtain ⟨i,lt,e⟩ := hk
    exact ⟨k,i,lt,e,fun a b ab bk eq => prev ⟨b,bk,a,ab,eq.symm⟩⟩

private structure Round (F : Frame) (n : Nat) : Prop where
  pos : 0 < n
  simple : Simple F (2*n)
  close : visit F (2*n) = visit F 0

private theorem first_return (r : Matchings F) : ∃ n, Round F n := by
  obtain ⟨_|k,i,lt,e,nd⟩ := first_hit r
  · contradiction
  have ne : i % 2 ≠ k % 2 := by
    intro same
    have back := r.back k
    rw [e] at back
    have f : visit F (i+1) = visit F k := by
      rw [visit,show step F i = step F k by simp only [step,same]]
      exact back
    by_cases eq : i = k
    · subst i
      exact (r.next k (r.mem k)).2.1 e
    exact nd (i+1) k (by omega) (by omega) f
  cases i with
  | zero =>
    have len : k+1 = 2*((k+1)/2) := by omega
    exact ⟨(k+1)/2,by omega,by rw [←len]; exact nd,by rw [←len]; exact e⟩
  | succ i =>
    have back := r.back k
    rw [e,show step F k = step F i by
      have eq : k % 2 = i % 2 := by omega
      simp only [step,eq],r.back] at back
    exact False.elim (nd i k (by omega) (by omega) back)

private theorem Round.top (r : Matchings F) (_c : Round F n) (i : Nat) (lt : i < 2*n) :
    Diagram.T F (visit F i) = visit F (T i) := by
  unfold T
  split
  · next even => rw [visit,step,ite_eq_left even]
  · next odd =>
      cases i with
      | zero => contradiction
      | succ i =>
        have even : i % 2 = 0 := by omega
        simpa only [step,ite_eq_left even,Nat.add_sub_cancel] using r.back i

private theorem Round.bottom (r : Matchings F) (c : Round F n) (i : Nat) (lt : i < 2*n) :
    Diagram.B F (visit F i) = visit F (lower n n i) := by
  unfold lower
  split
  · next even =>
      split
      · next zero =>
        subst i
        have pos := c.pos
        have back := r.back (2*n-1)
        have odd : (2*n-1) % 2 ≠ 0 := by omega
        rw [show 2*n-1+1 = 2*n by omega,c.close,step,ite_eq_right odd] at back
        exact back
      · next nonzero =>
        rw [ite_eq_right (Nat.ne_of_lt lt)]
        cases i with
        | zero => contradiction
        | succ i =>
          have odd : i % 2 ≠ 0 := by omega
          simpa only [step,ite_eq_right odd,Nat.add_sub_cancel] using r.back i
  · next odd =>
    have forward : Diagram.B F (visit F i) = visit F (i+1) := by
      rw [visit,step,ite_eq_right odd]
    split
    · next last => rw [forward,last,c.close]
    · next notLast => rw [ite_eq_right (show i ≠ 2*n-1 from by omega),forward]

private def Seen (F : Frame) (n : Nat) (x : Point) := ∃ i < 2*n, visit F i = x

private theorem follow (r : Matchings F) (c : Round F n) {x y : Point} {g : Signed.Row}
    (e : (x,y,g) ∈ F.top ++ F.bottom) (h : Seen F n x) : Seen F n y := by
  obtain ⟨i,lt,rfl⟩ := h
  rcases List.mem_append.mp e with a|a
  · refine ⟨T i,by unfold T; split <;> omega,?_⟩
    exact (c.top r i lt).symm.trans (r.top.get (List.mem_map_of_mem a))
  · refine ⟨lower n n i,?_,?_⟩
    · unfold lower
      split <;> split <;> first | omega | split <;> omega
    · exact (c.bottom r i lt).symm.trans (r.bottom.get (List.mem_map_of_mem a))

private theorem seen_iff (r : Matchings F) (d : Displays F m s) (c : Round F n)
    {x y : Point} (conn : Marked.Connected F x y) : Seen F n x ↔ Seen F n y := by
  induction conn with
  | self => rfl
  | edge h =>
    refine ⟨follow r c h,?_⟩
    rcases List.mem_append.mp h with a|a
    · exact follow r c (List.mem_append_left _ (d.reverse (b := false) a))
    · exact follow r c (List.mem_append_right _ (d.reverse (b := true) a))
  | symm _ ih => exact ih.symm
  | trans _ _ ih ij => exact ih.trans ij

/-- Number any connected displayed frame from its root. The upper
matching joins successive even and odd indices. The lower matching
closes the last odd index back to zero. -/
theorem enumerate_one (reg : Regular F) (d : Displays F m s) (v : Proper s)
    (one : Marked.cycles s = 1) : ∃ p, Coordinates F s.1.length s.1.length p := by
  have r : Matchings F := ⟨root_mem d v,d.gap_perfect reg false,d.gap_perfect reg true⟩
  obtain ⟨n,c⟩ := first_return r
  have points : ((List.range (2*n)).map (visit F)).Perm F.points := by
    apply (List.perm_ext_iff_of_nodup c.simple.nodup reg.top).mpr
    intro x
    constructor
    · intro hx
      obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
      exact r.mem i
    · intro hx
      have conn := Marked.connected_of_one_cycle v one d reg _ _ r.root hx
      have pos := c.pos
      obtain ⟨i,hi,e⟩ := (seen_iff r d c conn).mp ⟨0,by omega,rfl⟩
      exact List.mem_map.mpr ⟨i,List.mem_range.mpr hi,e⟩
  have size : F.points.length = 2 * s.1.length := by
    simpa [Frame.points] using d.top.length_eq.symm.trans (gaps_length ..)
  have eq := points.length_eq
  simp only [List.length_map,List.length_range,size] at eq
  rw [←show n = s.1.length by omega]
  exact ⟨visit F,points,rfl,c.top r,c.bottom r⟩

theorem enumerate_seven (reg : Regular F) (d : Displays F m s) (q : Marked.Q s) :
    ∃ p, Coordinates F 7 7 p := by
  simpa only [q.2.1] using enumerate_one reg d q.1 q.2.2.1

/-- A union of alternating cycles is closed under the two matchings. -/
private def Whole (F : Frame) (P : Point → Prop) : Prop :=
  (∀ a ∈ F.points, P (Diagram.T F a) ↔ P a) ∧
  (∀ a ∈ F.points, P (Diagram.B F a) ↔ P a)

private theorem Round.whole (r : Matchings F) (c : Round F n) :
    Whole F (Seen F n) := by
  have up (x : Point) (h : Seen F n x) : Seen F n (Diagram.T F x) := by
    obtain ⟨i,lt,rfl⟩ := h
    exact ⟨T i,by unfold T; split <;> omega,(c.top r i lt).symm⟩
  have dn (x : Point) (h : Seen F n x) : Seen F n (Diagram.B F x) := by
    obtain ⟨i,lt,rfl⟩ := h
    exact ⟨lower n n i,by unfold lower; split <;> split <;> first | omega | split <;> omega,
      (c.bottom r i lt).symm⟩
  constructor
  · intro a ma
    refine ⟨fun h => ?_,up a⟩
    have back : Diagram.T F (Diagram.T F a) = a := (r.top.closed ma).2.2
    exact back ▸ (up _ h)
  · intro a ma
    refine ⟨fun h => ?_,dn a⟩
    have back : Diagram.B F (Diagram.B F a) = a := (r.bottom.closed ma).2.2
    exact back ▸ (dn _ h)

private theorem Whole.visit_iff {P : Point → Prop} (h : Whole F P) (r : Matchings F)
    (i : Nat) : P (visit F i) ↔ P F.root := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [visit,step]
    split
    · exact (h.1 _ (r.mem i)).trans ih
    · exact (h.2 _ (r.mem i)).trans ih

private theorem Whole.move {G : Frame} {P : Point → Prop} {x y : Point}
    (h : Whole G P) (reg : Regular G) (conn : Marked.Connected G x y) : P x ↔ P y := by
  induction conn with
  | self => rfl
  | @edge a b g m =>
    rcases List.mem_append.mp m with m|m
    · rw [←Splice.partner_of_mem reg.top m]
      exact (h.1 a (List.mem_map_of_mem m)).symm
    · rw [←Splice.partner_of_mem reg.bottom m]
      exact (h.2 a (reg.shared.mem_iff.mpr (List.mem_map_of_mem m))).symm
  | symm _ ih => exact ih.symm
  | trans _ _ ih jh => exact ih.trans jh

open Seven.Fuse
variable {G : Frame} {x y : Point} {i : Nat} {D : Expansion}
  {t : State} {l : Place}

/-- A union of cycles containing both ends of the restored pair or
neither descends to a union of cycles after deletion. -/
private theorem Whole.descend {P : Point → Prop} (h : Whole F P) (reg : Regular F)
    (rev : Reversible F) (c : Cut F x y i G D) (same : P x ↔ P y) : Whole G P := by
  have mx : x ∈ F.points := c.points.mem_iff.mpr List.mem_cons_self
  have my : y ∈ F.points := c.points.mem_iff.mpr (List.mem_cons_of_mem _ List.mem_cons_self)
  obtain ⟨nx,rest⟩ := List.nodup_cons.mp (c.points.nodup reg.top)
  have pass (M N : Point → Point) (closed : ∀ a ∈ F.points, P (M a) ↔ P a)
      (cut : ∀ {a}, a ∈ F.points → a ≠ x → a ≠ y →
        N a = if M a = x then M y else if M a = y then M x else M a)
      (a : Point) (ma : a ∈ G.points) : P (N a) ↔ P a := by
    have hx : a ≠ x := fun e => nx (List.mem_cons_of_mem _ (e ▸ ma))
    have hy : a ≠ y := fun e => (List.nodup_cons.mp rest).1 (e ▸ ma)
    have mf := c.points.mem_iff.mpr (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ma))
    rw [cut mf hx hy]
    have e := closed a mf
    split
    · next eq => rw [eq] at e; exact (closed y my).trans (same.symm.trans e)
    split
    · next eq => rw [eq] at e; exact (closed x mx).trans (same.trans e)
    exact e
  exact ⟨pass _ _ h.1 (c.top reg rev),pass _ _ h.2 (c.bottom reg rev)⟩

/-- If the deletion is connected, any such union containing the root
is the whole diagram. The mate of x survives the splice. -/
private theorem Whole.cover {P : Point → Prop} (h : Whole F P) (reg : Regular F)
    (rev : Reversible F) (c : Cut F x y i G D) (d : Displays G l t) (q : Marked.Q t)
    (same : P x ↔ P y) (rt : P F.root) : ∀ a ∈ F.points, P a := by
  have gr := c.regular reg
  have step := h.descend reg rev c same
  have any (a : Point) (ma : a ∈ G.points) : P a :=
    (step.move gr (Marked.connected_of_one_cycle q.1 q.2.2.1 d gr _ _
      (root_mem d q.1) ma)).mp (c.root.symm ▸ rt)
  have mx : x ∈ F.points := c.points.mem_iff.mpr List.mem_cons_self
  have px : P x := by
    obtain ⟨_,_,_,_,_,_,_,_,_,_,u,_,_,_⟩ := c.spec
    apply (h.1 x mx).mp
    apply any
    rw [Diagram.T,Splice.partner_of_mem reg.top u.left]
    have ok := u.distinct reg.top
    simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or] at ok
    have a := c.points.mem_iff.mp (List.mem_map_of_mem (f := Prod.fst) u.left_back)
    exact (List.mem_cons.mp ((List.mem_cons.mp a).resolve_left (Ne.symm ok.1.2.1))).resolve_left
      (Ne.symm ok.2.1.1)
  intro a ma
  rcases List.mem_cons.mp (c.points.mem_iff.mp ma) with rfl|b
  · exact px
  rcases List.mem_cons.mp b with rfl|b
  · exact same.mp px
  exact any _ b

/-- Read the cycle through the root first, then the other one. The
point numbers are exactly the cyclic numbering of Appendix A.1. -/
private theorem two_numberings {H : Frame} {k j : Nat} (reg : Regular F)
    (r : Matchings F) (a : Round F k) (r' : Matchings H) (b : Round H j)
    (u : H.top = F.top) (v : H.bottom = F.bottom)
    (fresh : ¬ Seen F k H.root) (cover : ∀ w ∈ F.points, Seen F k w ∨ Seen H j w) :
    ∃ p, Coordinates F (k+j) k p := by
  let p := fun i => if i < 2*k then visit F i else visit H (i-2*k)
  have head {i} (h : i < 2*k) : p i = visit F i := ite_eq_left h
  have tail {i} (h : 2*k ≤ i) : p i = visit H (i-2*k) := ite_eq_right (by omega)
  have pos := a.pos
  have endT : Diagram.T F = Diagram.T H := by simp only [Diagram.T,u]
  have endB : Diagram.B F = Diagram.B H := by simp only [Diagram.B,v]
  have pts : H.points = F.points := by rw [Frame.points,u]; rfl
  have whole : Whole H (Seen F k) := by
    unfold Whole
    rw [pts,←endT,←endB]
    exact a.whole r
  have nd : ((List.range (2*(k+j))).map p).Nodup := by
    apply List.pairwise_iff_getElem.mpr
    intro i l hi hl lt eq
    rw [List.getElem_map,List.getElem_map,List.getElem_range,List.getElem_range] at eq
    simp only [List.length_map,List.length_range] at hl
    by_cases L : l < 2*k
    · rw [head L,head (Nat.lt_trans lt L)] at eq
      exact a.simple _ _ lt L eq
    rw [tail (Nat.le_of_not_lt L)] at eq
    by_cases I : i < 2*k
    · rw [head I] at eq
      exact fresh ((whole.visit_iff r' (l-2*k)).mp ⟨i,I,eq⟩)
    rw [tail (Nat.le_of_not_lt I)] at eq
    exact b.simple (i-2*k) (l-2*k) (by omega) (by omega) eq
  refine ⟨p,(List.perm_ext_iff_of_nodup nd reg.top).mpr ?_,head (by omega),?_,?_⟩
  · intro w
    constructor
    · intro hw
      obtain ⟨i,_,rfl⟩ := List.mem_map.mp hw
      unfold p
      split
      · exact r.mem i
      · exact (List.Perm.mem_iff (List.Perm.of_eq pts)).mp (r'.mem _)
    intro hw
    rcases cover w hw with ⟨i,lt,rfl⟩ | ⟨i,lt,rfl⟩
    · exact List.mem_map.mpr ⟨i,List.mem_range.mpr (by omega),head lt⟩
    · exact List.mem_map.mpr ⟨i+2*k,List.mem_range.mpr (by omega),by
        rw [tail (by omega),Nat.add_sub_cancel]⟩
  · intro i hi
    by_cases cut : i < 2*k
    · rw [head cut,a.top r i cut,head (show T i < 2*k by unfold T; split <;> omega)]
    have ge : 2*k ≤ T i := by unfold T; split <;> omega
    have shift : T (i-2*k) = T i-2*k := by unfold T; split <;> split <;> omega
    rw [tail (Nat.le_of_not_lt cut),tail ge,endT,b.top r' _ (by omega),shift]
  · intro i hi
    by_cases cut : i < 2*k
    · have eq : lower (k+j) k i = lower k k i := by
        unfold lower
        repeat' first | omega | split
      have lt : lower k k i < 2*k := by
        unfold lower
        repeat' first | omega | split
      rw [head cut,a.bottom r i cut,eq,head lt]
    have ge : 2*k ≤ lower (k+j) k i := by
      unfold lower
      repeat' first | omega | split
    have eq : lower j j (i-2*k) = lower (k+j) k i-2*k := by
      unfold lower
      repeat' first | omega | split
    rw [tail (Nat.le_of_not_lt cut),tail ge,endB,b.bottom r' _ (by omega),eq]

/-- The only possible second cycle runs through the remaining end
of the restored pair. If both ends lie on the root cycle, that
cycle already covers every point. -/
private theorem number_from_pair (reg : Regular F) (r : Matchings F) (rev : Reversible F)
    (c : Cut F x y i G D) (d : Displays G l t) (q : Marked.Q t)
    (k : Nat) (a : Round F k) : ∃ n p, k ≤ n ∧ Coordinates F n k p := by
  have pos := a.pos
  have rt : Seen F k F.root := ⟨0,by omega,rfl⟩
  have whole := a.whole r
  by_cases split : Seen F k x ∧ Seen F k y
  · have all := whole.cover reg rev c d q (iff_of_true split.1 split.2) rt
    refine ⟨k,visit F,Nat.le_refl _,(List.perm_ext_iff_of_nodup a.simple.nodup reg.top).mpr ?_,
      rfl,a.top r,a.bottom r⟩
    intro p
    constructor
    · intro hp
      obtain ⟨i,_,rfl⟩ := List.mem_map.mp hp
      exact r.mem i
    intro hp
    obtain ⟨i,hi,eq⟩ := all p hp
    exact List.mem_map.mpr ⟨i,List.mem_range.mpr hi,eq⟩
  have mx : x ∈ F.points := c.points.mem_iff.mpr List.mem_cons_self
  have my : y ∈ F.points := c.points.mem_iff.mpr (List.mem_cons_of_mem _ List.mem_cons_self)
  obtain ⟨w,mw,fresh,ends⟩ :
      ∃ w ∈ F.points, ¬ Seen F k w ∧ (Seen F k x ∨ x = w) ∧ (Seen F k y ∨ y = w) := by
    by_cases hx : Seen F k x
    · exact ⟨y,my,fun hy => split ⟨hx,hy⟩,.inl hx,.inr rfl⟩
    have hy : Seen F k y := by
      apply Classical.byContradiction
      intro missing
      exact hx (whole.cover reg rev c d q (iff_of_false hx missing) rt x mx)
    exact ⟨x,mx,hx,.inr rfl,.inl hy⟩
  let H := { F with root := w }
  have r' : Matchings H := ⟨mw,r.top,r.bottom⟩
  obtain ⟨j,b⟩ := first_return r'
  have pos' := b.pos
  have begin' : Seen H j w := ⟨0,by omega,rfl⟩
  have extra : Whole F (Seen H j) := b.whole r'
  have union : Whole F (fun z => Seen F k z ∨ Seen H j z) :=
    ⟨fun u h => or_congr (whole.1 u h) (extra.1 u h),
     fun u h => or_congr (whole.2 u h) (extra.2 u h)⟩
  have gather {z} (h : Seen F k z ∨ z = w) : Seen F k z ∨ Seen H j z :=
    h.imp id (fun (e : z = w) => e.symm ▸ begin')
  have both := union.cover reg rev c d q (iff_of_true (gather ends.1) (gather ends.2)) (.inl rt)
  obtain ⟨p,coord⟩ := two_numberings reg r a r' b rfl rfl fresh both
  exact ⟨k+j,p,by omega,coord⟩

/-- The root cannot lie on a two-point cycle. If its two neighbours
were equal, the hypothesis on the tails would leave that common
neighbour untouched, giving the same two-point cycle after deletion. -/
theorem root_neighbors (c : Cut F x y i G D) (reg : Regular F) (rev : Reversible F)
    (d : Displays G l t) (q : Marked.Q t)
    (safe : (x ≠ Diagram.T F F.root ∧ y ≠ Diagram.T F F.root) ∨
            (x ≠ Diagram.B F F.root ∧ y ≠ Diagram.B F F.root)) :
    Diagram.T F F.root ≠ Diagram.B F F.root := by
  intro edge
  obtain ⟨p,num⟩ := enumerate_seven (c.regular reg) d q
  have neq : Diagram.T G G.root ≠ Diagram.B G G.root := by
    rw [←num.root,num.top 0 (by decide),num.bottom 0 (by decide)]
    exact mt (num.inj (c.regular reg) (by decide : 1 < 2*7) (by decide : 13 < 2*7)).mp (by decide)
  have rt : F.root ∈ G.points := c.root ▸ root_mem d q.1
  have mf := c.points.mem_iff.mpr (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ rt))
  obtain ⟨nx,rest⟩ := List.nodup_cons.mp (c.points.nodup reg.top)
  have hx : F.root ≠ x := fun e => nx (List.mem_cons_of_mem _ (e ▸ rt))
  have hy : F.root ≠ y := fun e => (List.nodup_cons.mp rest).1 (e ▸ rt)
  rw [edge,or_self] at safe
  apply neq
  simp only [c.root,c.top reg rev mf hx hy,c.bottom reg rev mf hx hy,edge,
    ite_eq_right (Ne.symm safe.1),ite_eq_right (Ne.symm safe.2)]

/-- §§8.2 and 9.2. Recover the cyclic numbering using the two
matching walks, including the case in which there is just one. -/
theorem opened_cycles (c : Cut F x y i G D) (reg : Regular F) (h : Displays F m s)
    (d : Displays G l t) (q : Marked.Q t)
    (safe : (x ≠ Diagram.T F F.root ∧ y ≠ Diagram.T F F.root) ∨
            (x ≠ Diagram.B F F.root ∧ y ≠ Diagram.B F F.root)) :
    ∃ k p, 2 ≤ k ∧ k ≤ 8 ∧ Coordinates F 8 k p := by
  have rt : F.root ∈ G.points := c.root ▸ root_mem d q.1
  have r : Matchings F :=
    ⟨c.points.mem_iff.mpr (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ rt)),
      h.gap_perfect reg false,h.gap_perfect reg true⟩
  obtain ⟨k,a⟩ := first_return r
  have lo : 2 ≤ k := by
    have pos := a.pos
    apply Classical.byContradiction
    intro small
    have k1 : k = 1 := by omega
    subst k
    apply root_neighbors c reg h.reversible d q safe
    exact (a.top r 0 (by decide)).trans (a.bottom r 0 (by decide)).symm
  obtain ⟨n,p,le,num⟩ := number_from_pair reg r h.reversible c d q k a
  have len : G.points.length = 14 := by
    simpa [Frame.points,q.2.1] using d.top.length_eq.symm.trans (gaps_length ..)
  have size := num.points.length_eq.trans c.points.length_eq
  simp only [List.length_map,List.length_range,List.length_cons,len] at size
  have eq : n = 8 := by omega
  subst n
  exact ⟨k,p,lo,le,num⟩

end Qwe.Rauzy.EightPairs
