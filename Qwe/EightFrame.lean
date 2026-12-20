import Qwe.EightNumber
import Qwe.SevenFusePair

/-! Coordinates of contracted labelled matchings. Gap coding changes
the directed words but leaves the endpoints of each surviving edge
unchanged. The numbering statements use the original point map even
when the intermediate diagram is not yet displayed. -/

namespace Qwe.Rauzy

namespace Diagram

def Reversible (F : Frame) : Prop :=
  ∀ (s : Bool) {a b : Point} {g : Signed.Row}, (a,b,g) ∈ F.row s →
    (b,a,Signed.bar g) ∈ F.row s

theorem Displays.reversible {F : Frame} {m : Place} {s : State}
    (d : Displays F m s) : Reversible F := fun _ _ _ _ h => d.reverse h

end Diagram

open Diagram

namespace EightPairs

structure Coordinates (F : Frame) (n k : Nat) (p : Nat → Point) : Prop where
  points : ((List.range (2*n)).map p).Perm F.points
  root : p 0 = F.root
  top : ∀ i, i < 2*n → Diagram.T F (p i) = p (T i)
  bottom : ∀ i, i < 2*n → Diagram.B F (p i) = p (lower n k i)

private theorem inj_on {l : List Nat} {p : Nat → Point} (h : (l.map p).Nodup)
    {x y : Nat} (hx : x ∈ l) (hy : y ∈ l) (eq : p x = p y) : x = y := by
  induction l with
  | nil => contradiction
  | cons z l ih =>
    obtain ⟨hu,ht⟩ := List.nodup_cons.mp h
    rcases List.mem_cons.mp hx with rfl|a <;> rcases List.mem_cons.mp hy with rfl|b
    · rfl
    · exact False.elim (hu (List.mem_map.mpr ⟨_,b,eq.symm⟩))
    · exact False.elim (hu (List.mem_map.mpr ⟨_,a,eq⟩))
    · exact ih ht a b

variable {F : Frame} {n k : Nat} {p : Nat → Point}

theorem Coordinates.mem (h : Coordinates F n k p) {i : Nat} (hi : i < 2*n) :
    p i ∈ F.points :=
  h.points.mem_iff.mp (List.mem_map.mpr ⟨i,List.mem_range.mpr hi,rfl⟩)

theorem Coordinates.inj (h : Coordinates F n k p) (r : Regular F)
    {x y : Nat} (hx : x < 2*n) (hy : y < 2*n) : p x = p y ↔ x = y :=
  ⟨inj_on (h.points.symm.nodup r.top) (List.mem_range.mpr hx) (List.mem_range.mpr hy),
    congrArg p⟩

theorem Coordinates.preimage (h : Coordinates F n k p) {x : Point} (hx : x ∈ F.points) :
    ∃ i, i < 2*n ∧ p i = x := by
  obtain ⟨i,hi,q⟩ := List.mem_map.mp (h.points.mem_iff.mpr hx)
  exact ⟨i,List.mem_range.mp hi,q⟩

end EightPairs

namespace Seven.Fuse

variable {F G : Frame} {x y : Point} {i : Nat} {D : Expansion}

theorem Cut.exists_of_ne {m : Place} {s : State} (d : Displays F m s) (r : Regular F)
    (hx : x ∈ F.points) (hy : y ∈ F.points) (ne : x ≠ y) (nt : Diagram.T F x ≠ y)
    (nb : Diagram.B F x ≠ y) (i : Nat) : ∃ G D, Cut F x y i G D := by
  obtain ⟨_,a⟩ := Splice.exists_of_ne d r false hx hy ne nt
  obtain ⟨_,b⟩ := Splice.exists_of_ne d r true hx hy ne nb
  exact ⟨_,_,⟨_,_,_,_,_,_,_,_,_,_,a,b,rfl,rfl⟩⟩


theorem Cut.root (c : Cut F x y i G D) : G.root = F.root := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,rfl,_⟩ := c.spec
  rfl

theorem Cut.points (c : Cut F x y i G D) : F.points.Perm (x :: y :: G.points) := by
  obtain ⟨a,b,_,_,_,_,_,_,u,_,old,_,rfl,_⟩ := c.spec
  simpa [Frame.points,cutEdges,List.map_map,Function.comp_def,arc] using
    old.points (slot false false)

private def Reverse (E : List Arc) :=
  ∀ {a b : Point} {g : Signed.Row}, (a,b,g) ∈ E → (b,a,Signed.bar g) ∈ E

variable {E u : List Arc} {a b z : Point} {g h : Signed.Row}

private theorem reversed (p : Splice E x y a b g h u) (nd : (E.map Prod.fst).Nodup)
    (rev : Reverse E) (s : Bool) : Reverse (cutEdges s a b u) := by
  intro i j w m
  rcases List.mem_append.mp m with m | m
  · apply List.mem_append_left
    simp only [both,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at m
    rcases m with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩ <;> simp [both]
  · apply List.mem_append_right
    obtain ⟨⟨i',j',w'⟩,edge,eq⟩ := List.mem_map.mp m
    obtain ⟨rfl,rfl,rfl⟩ := show i' = i ∧ j' = j ∧ code w' = w by simpa [arc] using eq
    have rest := p.mem_iff.mpr (rev (p.mem_iff.mp (List.mem_append_right _ edge)))
    have distinct := (List.nodup_append.mp (show
      ([x,a,y,b] ++ u.map Prod.fst).Nodup from (p.symm.map Prod.fst).nodup nd)).2.2
    have out : i' ∉ [x,a,y,b] :=
      fun m => distinct i' m i' (List.mem_map_of_mem edge) rfl
    simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at out
    simp [both,out.1,out.2.1,out.2.2.1,out.2.2.2] at rest
    exact List.mem_map.mpr ⟨_,rest,by simp [arc,code_bar]⟩

theorem Cut.reversible (c : Cut F x y i G D) (r : Regular F)
    (rev : Reversible F) : Reversible G := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,up,dn,rfl,_⟩ := c.spec
  intro s
  cases s
  · exact reversed up r.top (rev false) false
  · exact reversed dn r.bottom (rev true) true

private theorem bypass_row (p : Splice E x y a b g h u) (nd : (E.map Prod.fst).Nodup)
    (rev : Reverse E) (s : Bool) (mz : z ∈ E.map Prod.fst) (zx : z ≠ x) (zy : z ≠ y) :
    let M := partner (endpoints E)
    partner (endpoints (cutEdges s a b u)) z =
      if M z = x then M y else if M z = y then M x else M z := by
  have same : endpoints (cutEdges s a b u) = endpoints (both a b (slot s false) ++ u) := by
    simp [endpoints,cutEdges,List.map_map,Function.comp_def,arc]
  have xy : x ≠ y := (List.nodup_cons.mp (p.distinct nd)).1 ∘ (fun eq =>
    List.mem_cons.mpr (Or.inl eq))
  have u1 := Splice.partner_of_mem nd p.left
  have u2 := Splice.partner_of_mem nd p.right
  have nw := p.new_edge nd (slot s false)
  dsimp only
  rw [same,u1,u2]
  by_cases za : z = a
  · rw [za,nw.1,Splice.partner_of_mem nd p.left_back,ite_eq_left rfl]
  by_cases zb : z = b
  · rw [zb,nw.2.1,Splice.partner_of_mem nd p.right_back,ite_eq_right xy.symm,ite_eq_left rfl]
  rw [(p.keep nd (slot s false) mz zx zy za zb).1]
  obtain ⟨⟨z,w,l⟩,m,rfl⟩ := List.mem_map.mp mz
  have back := Splice.partner_of_mem nd (rev m)
  have wx : w ≠ x := fun e => za (back.symm.trans (e ▸ u1))
  have wy : w ≠ y := fun e => zb (back.symm.trans (e ▸ u2))
  simp only [Splice.partner_of_mem nd m,ite_eq_right wx,ite_eq_right wy]

theorem Cut.top (c : Cut F x y i G D) (r : Regular F) (rev : Reversible F)
    {z : Point} (mz : z ∈ F.points) (zx : z ≠ x) (zy : z ≠ y) :
    T G z = if T F z = x then T F y else if T F z = y then T F x else T F z := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,up,_,rfl,_⟩ := c.spec
  exact bypass_row up r.top (rev false) false mz zx zy

theorem Cut.bottom (c : Cut F x y i G D) (r : Regular F) (rev : Reversible F)
    {z : Point} (mz : z ∈ F.points) (zx : z ≠ x) (zy : z ≠ y) :
    B G z = if B F z = x then B F y else if B F z = y then B F x else B F z := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,dn,rfl,_⟩ := c.spec
  exact bypass_row dn r.bottom (rev true) true (r.shared.mem_iff.mp mz) zx zy


end Seven.Fuse

open Seven.Fuse

namespace EightPairs

variable {F G H : Frame} {n k i j : Nat} {p : Nat → Point} {e f : Pair}
  {D E : Expansion} {ids : List Nat} {t b : Nat → Nat}

/-- Coordinates retained in the original numbering. -/
structure Indexed (F : Frame) (ids : List Nat) (t b : Nat → Nat) (p : Nat → Point) : Prop where
  points : (ids.map p).Perm F.points
  root : p 0 = F.root
  top : ∀ i, i ∈ ids → Diagram.T F (p i) = p (t i)
  bottom : ∀ i, i ∈ ids → Diagram.B F (p i) = p (b i)

theorem Coordinates.indexed (h : Coordinates F n k p) :
    Indexed F (List.range (2*n)) T (lower n k) p :=
  ⟨h.points,h.root,fun i hi => h.top i (List.mem_range.mp hi),
    fun i hi => h.bottom i (List.mem_range.mp hi)⟩

theorem Indexed.number {u : Nat → Nat} (h : Indexed F ids t b p)
    (nu : Numbered n k t b ids u) : Coordinates F n k (p ∘ u) := by
  constructor
  · rw [← List.map_map]
    exact (nu.points.map p).trans h.points
  · exact (congrArg p nu.root).trans h.root
  · exact fun i hi => (h.top _ (nu.mem hi)).trans (congrArg p (nu.top i hi))
  · exact fun i hi => (h.bottom _ (nu.mem hi)).trans (congrArg p (nu.bottom i hi))

theorem Indexed.mem (h : Indexed F ids t b p) {i : Nat} (hi : i ∈ ids) : p i ∈ F.points :=
  h.points.mem_iff.mp (List.mem_map.mpr ⟨i,hi,rfl⟩)

theorem Indexed.inj (h : Indexed F ids t b p) (r : Regular F)
    {x y : Nat} (hx : x ∈ ids) (hy : y ∈ ids) : p x = p y ↔ x = y :=
  ⟨inj_on (h.points.symm.nodup r.top) hx hy,congrArg p⟩

private theorem remove_pair {x y : Nat} (nd : ids.Nodup) (hx : x ∈ ids)
    (hy : y ∈ ids) (ne : x ≠ y) :
    ids.Perm (x :: y :: ids.filter fun i => decide (Avoid (x,y) i)) := by
  have withoutX : x ∉ ids.filter (fun i => decide (Avoid (x,y) i)) := by
    simp [Avoid]
  have withoutY : y ∉ ids.filter (fun i => decide (Avoid (x,y) i)) := by
    simp [Avoid]
  have small := (show (ids.filter (fun i => decide (Avoid (x,y) i))).Sublist ids from
    List.filter_sublist).nodup nd
  apply (List.perm_ext_iff_of_nodup nd (List.nodup_cons.mpr
    ⟨by simp only [List.mem_cons,ne,withoutX,or_self,not_false_eq_true],
      List.nodup_cons.mpr ⟨withoutY,small⟩⟩)).mpr
  intro z
  by_cases a : z = x
  · simp [a,hx]
  by_cases b : z = y
  · simp [b,hy]
  simp [a,b,Avoid,Ne.symm a,Ne.symm b]

theorem Indexed.cut (h : Indexed F ids t b p) (r : Regular F) (rev : Reversible F)
    (nd : ids.Nodup) (tx : ∀ z, z ∈ ids → t z ∈ ids) (bx : ∀ z, z ∈ ids → b z ∈ ids)
    (hx : e.1 ∈ ids) (hy : e.2 ∈ ids) (ne : e.1 ≠ e.2)
    (c : Cut F (p e.1) (p e.2) i G D) :
    Indexed G (ids.filter fun z => decide (Avoid e z)) (bypass t e) (bypass b e) p := by
  constructor
  · have perm := ((remove_pair nd hx hy ne).map p).symm.trans (h.points.trans c.points)
    exact perm.cons_inv.cons_inv
  · exact h.root.trans c.root.symm
  · intro z hz
    obtain ⟨mz,out⟩ := List.mem_filter.mp hz
    have a := of_decide_eq_true out
    have zx := mt (h.inj r mz hx).mp a.1.symm
    have zy := mt (h.inj r mz hy).mp a.2.symm
    rw [c.top r rev (h.mem mz) zx zy]
    simp only [h.top z mz,h.top e.1 hx,h.top e.2 hy,h.inj r (tx z mz) hx,
      h.inj r (tx z mz) hy,bypass,apply_ite p]
  · intro z hz
    obtain ⟨mz,out⟩ := List.mem_filter.mp hz
    have a := of_decide_eq_true out
    have zx := mt (h.inj r mz hx).mp a.1.symm
    have zy := mt (h.inj r mz hy).mp a.2.symm
    rw [c.bottom r rev (h.mem mz) zx zy]
    simp only [h.bottom z mz,h.bottom e.1 hx,h.bottom e.2 hy,h.inj r (bx z mz) hx,
      h.inj r (bx z mz) hy,bypass,apply_ite p]

private theorem top_bound {z : Nat} (hz : z < 2*n) : T z < 2*n := by
  unfold T; split <;> omega

private theorem bottom_bound {z : Nat} (lo : 2 ≤ k) (hi : k ≤ n) (hz : z < 2*n) :
    lower n k z < 2*n := by
  unfold lower; split <;> split <;> first | omega | split <;> omega

theorem Coordinates.after_one (h : Coordinates F 8 k p) (r : Regular F)
    (rev : Reversible F) (lo : 2 ≤ k) (hi : k ≤ 8) (a : Admissible k e)
    (c : Cut F (p e.1) (p e.2) i G D) :
    Indexed G (remaining 8 e) (bypass T e) (bypass (B k) e) p :=
  h.indexed.cut r rev List.nodup_range
    (fun _ m => List.mem_range.mpr (top_bound (List.mem_range.mp m)))
    (fun _ m => List.mem_range.mpr (bottom_bound lo hi (List.mem_range.mp m)))
    (List.mem_range.mpr (Nat.lt_trans a.2.1 a.2.2.1))
    (List.mem_range.mpr a.2.2.1) (Nat.ne_of_lt a.2.1) c

theorem Coordinates.seven (h : Coordinates F 8 k p) (r : Regular F)
    (rev : Reversible F) (lo : 2 ≤ k) (hi : k ≤ 8) (a : Admissible k e)
    (c : Cut F (p e.1) (p e.2) i G D) :
    ∃ u, Coordinates G 7 7 (p ∘ u) := by
  obtain ⟨u,v⟩ := number_seven lo hi a
  exact ⟨u,(h.after_one r rev lo hi a c).number v⟩


private theorem closed_seven (lo : 2 ≤ k) (hi : k ≤ 8) (a : Admissible k e) :
    (∀ z, z ∈ remaining 8 e → bypass T e z ∈ remaining 8 e) ∧
    (∀ z, z ∈ remaining 8 e → bypass (B k) e z ∈ remaining 8 e) := by
  obtain ⟨u,h⟩ := number_seven lo hi a
  constructor
  · intro z m
    obtain ⟨i,hi,rfl⟩ := h.preimage m
    rw [h.top i hi]
    exact h.mem (top_bound hi)
  · intro z m
    obtain ⟨i,hi,rfl⟩ := h.preimage m
    rw [h.bottom i hi]
    exact h.mem (bottom_bound (by decide) (by decide) hi)

theorem Coordinates.after_two (h : Coordinates F 8 k p) (r : Regular F)
    (rev : Reversible F) (lo : 2 ≤ k) (hi : k ≤ 8) (a : Admissible k e)
    (b : Admissible k f) (s : Step k e f) (c : Cut F (p e.1) (p e.2) i G D)
    (d : Cut G (p f.1) (p f.2) j H E) :
    Indexed H ((remaining 8 e).filter fun z => decide (Avoid f z))
      (bypass (bypass T e) f) (bypass (bypass (B k) e) f) p := by
  obtain ⟨up,dn⟩ := closed_seven lo hi a
  exact (h.after_one r rev lo hi a c).cut (c.regular r) (c.reversible r rev)
    (remaining_nodup _ _) up dn
    (mem_remaining.mpr ⟨Nat.lt_trans b.2.1 b.2.2.1,s.1.1⟩)
    (mem_remaining.mpr ⟨b.2.2.1,s.1.2.1⟩) (Nat.ne_of_lt b.2.1) d

theorem Coordinates.six (h : Coordinates F 8 k p) (r : Regular F)
    (rev : Reversible F) (lo : 2 ≤ k) (hi : k ≤ 8) (a : Admissible k e)
    (b : Admissible k f) (s : Step k e f) (c : Cut F (p e.1) (p e.2) i G D)
    (d : Cut G (p f.1) (p f.2) j H E) :
    ∃ l u, 2 ≤ l ∧ l ≤ 6 ∧ Coordinates H 6 l (p ∘ u) := by
  obtain ⟨l,u,x,y,v⟩ := number_six lo hi a b s
  exact ⟨l,u,x,y,(h.after_two r rev lo hi a b s c d).number v⟩


private theorem extract {l L : List Arc} (nl : (l.map Prod.fst).Nodup)
    (nL : (L.map Prod.fst).Nodup) (sub : l ⊆ L) : ∃ u, (l ++ u).Perm L := by
  have reduce {u : List Arc} (h : (u.map Prod.fst).Nodup) : u.Nodup :=
    List.Pairwise.of_map Prod.fst (fun _ _ ne eq => ne (congrArg Prod.fst eq)) h
  let u := L.filter fun e => decide (e ∉ l)
  have nd : (l ++ u).Nodup := by
    refine List.nodup_append.mpr ⟨reduce nl,List.filter_sublist.nodup (reduce nL),?_⟩
    rintro a ha b hb rfl
    exact (of_decide_eq_true (List.mem_filter.mp hb).2) ha
  refine ⟨u,(List.perm_ext_iff_of_nodup nd (reduce nL)).mpr ?_⟩
  intro z
  by_cases m : z ∈ l
  · simp [m,sub m]
  simp [u,m]

private theorem splice_of_free {x y : Point} (r : Regular F) (rev : Reversible F)
    (s : Bool) (mx : x ∈ F.points) (my : y ∈ F.points) (ne : x ≠ y)
    (fx : partner (endpoints (F.row s)) x ≠ x) (fy : partner (endpoints (F.row s)) y ≠ y)
    (xy : partner (endpoints (F.row s)) x ≠ y) :
    ∃ a b g h u, Splice (F.row s) x y a b g h u := by
  let M := partner (endpoints (F.row s))
  have nd := r.row_nodup s
  have edge (z : Point) (m : z ∈ F.points) : ∃ g, (z,M z,g) ∈ F.row s := by
    obtain ⟨⟨z,w,g⟩,a,rfl⟩ := List.mem_map.mp ((r.row_support s).mem_iff.mpr m)
    exact ⟨g,by unfold M; rw [Splice.partner_of_mem nd a]; exact a⟩
  obtain ⟨g,u⟩ := edge x mx
  obtain ⟨h,v⟩ := edge y my
  have xx : M (M x) = x := Splice.partner_of_mem nd (rev s u)
  have yy : M (M y) = y := Splice.partner_of_mem nd (rev s v)
  have yx : x ≠ M y := fun e => xy ((congrArg M e).trans yy)
  have diff : M x ≠ M y := fun e => ne (xx.symm.trans ((congrArg M e).trans yy))
  refine ⟨M x,M y,g,h,?_⟩
  apply extract _ nd
  · intro z m
    simp only [both,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl
    · exact u
    · exact rev s u
    · exact v
    · exact rev s v
  · change [x,M x,y,M y].Nodup
    change M x ≠ x at fx
    change M y ≠ y at fy
    change M x ≠ y at xy
    simp [fx.symm,fy.symm,ne,xy,yx,diff]

private theorem cut_of_free {x y : Point} (r : Regular F) (rev : Reversible F)
    (mx : x ∈ F.points) (my : y ∈ F.points) (ne : x ≠ y)
    (free : ∀ z, z ∈ F.points → Diagram.T F z ≠ z ∧ Diagram.B F z ≠ z)
    (nt : Diagram.T F x ≠ y) (nb : Diagram.B F x ≠ y) (i : Nat) :
    ∃ G D, Cut F x y i G D := by
  obtain ⟨_,_,_,_,_,up⟩ :=
    splice_of_free r rev false mx my ne (free x mx).1 (free y my).1 nt
  obtain ⟨_,_,_,_,_,dn⟩ :=
    splice_of_free r rev true mx my ne (free x mx).2 (free y my).2 nb
  exact ⟨_,_,⟨_,_,_,_,_,_,_,_,_,_,up,dn,rfl,rfl⟩⟩

theorem Coordinates.free (h : Coordinates F n k p) (r : Regular F)
    (lo : 2 ≤ k) (hi : k ≤ n) :
    ∀ z, z ∈ F.points → Diagram.T F z ≠ z ∧ Diagram.B F z ≠ z := by
  intro z hz
  obtain ⟨x,hx,rfl⟩ := h.preimage hz
  rw [h.top x hx,h.bottom x hx]
  constructor
  · intro eq
    have e := (h.inj r (top_bound hx) hx).mp eq
    unfold T at e
    split at e <;> omega
  · intro eq
    have e := (h.inj r (bottom_bound lo hi hx) hx).mp eq
    unfold lower at e
    split at e <;> split at e <;> first | omega | split at e <;> omega

theorem Admissible.apart (a : Admissible k e) : T e.1 ≠ e.2 ∧ B k e.1 ≠ e.2 := by
  obtain ⟨_,_,_,_,q⟩ := a
  constructor
  · unfold T; split <;> split at q <;> omega
  · unfold B; split at q <;> split <;> split <;> first | omega | split <;> omega

theorem Coordinates.first_cut (h : Coordinates F 8 k p) (r : Regular F)
    (rev : Reversible F) (lo : 2 ≤ k) (hi : k ≤ 8) (a : Admissible k e) (i : Nat) :
    ∃ G D, Cut F (p e.1) (p e.2) i G D := by
  have x : e.1 < 2*8 := Nat.lt_trans a.2.1 a.2.2.1
  have y : e.2 < 2*8 := a.2.2.1
  apply cut_of_free r rev (h.mem x) (h.mem y)
    (mt (h.inj r x y).mp (Nat.ne_of_lt a.2.1)) (h.free r lo hi) _ _ i
  · rw [h.top _ x]
    exact mt (h.inj r (top_bound x) y).mp a.apart.1
  · rw [h.bottom _ x]
    exact mt (h.inj r (bottom_bound lo hi x) y).mp a.apart.2

theorem Coordinates.second_cut (h : Coordinates F 8 k p) (r : Regular F)
    (rev : Reversible F) (lo : 2 ≤ k) (hi : k ≤ 8) (a : Admissible k e)
    (b : Admissible k f) (s : Step k e f) (c : Cut F (p e.1) (p e.2) i G D)
    (j : Nat) : ∃ H E, Cut G (p f.1) (p f.2) j H E := by
  have x : f.1 ∈ remaining 8 e :=
    mem_remaining.mpr ⟨Nat.lt_trans b.2.1 b.2.2.1,s.1.1⟩
  have y : f.2 ∈ remaining 8 e := mem_remaining.mpr ⟨b.2.2.1,s.1.2.1⟩
  have g := h.after_one r rev lo hi a c
  have rg := c.regular r
  obtain ⟨_,coords⟩ := h.seven r rev lo hi a c
  obtain ⟨up,dn⟩ := closed_seven lo hi a
  apply cut_of_free rg (c.reversible r rev) (g.mem x) (g.mem y)
    (mt (g.inj rg x y).mp (Nat.ne_of_lt b.2.1))
    (coords.free rg (by decide) (by decide)) _ _ j
  · rw [g.top _ x]
    exact mt (g.inj rg (up _ x) y).mp s.1.2.2.1
  · rw [g.bottom _ x]
    exact mt (g.inj rg (dn _ x) y).mp s.1.2.2.2.1

end EightPairs
end Qwe.Rauzy
