import Qwe.SevenShort

/-! §9.4. In the four-point case splice the two matchings at (2,t).
The two new edges attach the remaining neighbours of t to the root.
All other cycles are unchanged. -/
namespace Qwe.Rauzy.Seven.ShortMerge
open Diagram Marked Forest Fuse
open scoped Classical
variable {F G : Frame} {m n : Place} {s u : State} {D : Expansion} {i : Nat}
  {x y z w a b : Point} {g h : Signed.Row} {L : List Arc} {j : Bool}

private theorem adjacent (reg : Regular F) (j : Bool) (a : x ∈ F.points) :
    Connected F x (partner (endpoints (F.row j)) x) := by
  obtain ⟨⟨x,y,k⟩,arc,rfl⟩ := List.mem_map.mp ((reg.row_support j).mem_iff.mpr a)
  rw [Splice.partner_of_mem (reg.row_nodup j) arc]
  cases j
  · exact .edge (List.mem_append_left _ arc)
  · exact .edge (List.mem_append_right _ arc)

private theorem edge (j : Bool) (e : (x,y,g) ∈ F.row j) : Connected F x y := by
  cases j
  · exact .edge (List.mem_append_left _ e)
  · exact .edge (List.mem_append_right _ e)

private theorem point_perm (p : Splice (F.row j) x y a b g h L)
    (q : G.row j = cutEdges j a b L) (r : Regular F) (t : Regular G) :
    F.points.Perm (x :: y :: G.points) := by
  have eq : (G.row j).map Prod.fst = (both a b (slot j false) ++ L).map Prod.fst := by
    rw [q]
    simp [cutEdges,List.map_map,Function.comp_def,arc]
  exact (r.row_support j).symm.trans ((p.points (slot j false)).trans
    (.cons x (.cons y (eq ▸ t.row_support j))))

private theorem fresh (q : G.row j = cutEdges j a b L) :
    Connected G a b := by
  apply edge (g := slot j false) j
  rw [q]
  exact List.mem_cons_self

private theorem lift_old (p : Splice (F.row j) x y a b g h L)
    (q : G.row j = cutEdges j a b L) (r : Regular F) (t : Regular G)
    (hz : z ∈ G.points) (hw : w ∈ G.points)
    (old : partner (endpoints (F.row j)) z = w) :
    Connected G z w := by
  have perm := point_perm p q r t
  obtain ⟨n,rest⟩ := List.nodup_cons.mp (perm.nodup r.top)
  have ny := (List.nodup_cons.mp rest).1
  have miss (z) (hz : z ∈ G.points) : z ≠ x ∧ z ≠ y :=
    ⟨fun eq => n (List.mem_cons_of_mem _ (eq ▸ hz)),fun eq => ny (eq ▸ hz)⟩
  have m : z ∈ F.points := perm.mem_iff.mpr (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hz))
  obtain ⟨⟨z,w',k⟩,hk,rfl⟩ := List.mem_map.mp ((r.row_support j).mem_iff.mpr m)
  rw [Splice.partner_of_mem (r.row_nodup j) hk] at old
  subst w'
  have keep := p.survives (slot j false) hk (miss _ hz).1 (miss _ hz).2 (miss _ hw).1 (miss _ hw).2
  rcases List.mem_append.mp keep with m|m
  · apply edge (g := k) j
    rw [q]
    exact List.mem_append_left _ m
  apply edge (g := code k) j
  rw [q]
  exact List.mem_append_right _ (List.mem_map_of_mem (f := arc) m)

private def fold (G : Frame) (z : Point) := if z ∈ G.points then z else G.root

private theorem attach (p : Splice (F.row j) x y a b g h L)
    (q : G.row j = cutEdges j a b L) (r : Regular F) (t : Regular G)
    (disp : Displays G n u) (touch : Connected G G.root a ∨ Connected G G.root b)
    {k : Signed.Row} (hk : (z,w,k) ∈ F.row j) : Connected G (fold G z) (fold G w) := by
  have perm := point_perm p q r t
  obtain ⟨nx,rest⟩ := List.nodup_cons.mp (perm.nodup r.top)
  have ny := (List.nodup_cons.mp rest).1
  have fx : fold G x = G.root := ite_eq_right (fun m => nx (List.mem_cons_of_mem _ m))
  have fy : fold G y = G.root := ite_eq_right ny
  have fa : Connected G G.root (fold G a) := by
    unfold fold
    split
    · exact touch.elim id (fun c => c.trans (fresh q).symm)
    · exact .self _
  have fb : Connected G G.root (fold G b) := by
    unfold fold
    split
    · exact touch.elim (fun c => c.trans (fresh q)) id
    · exact .self _
  have old := p.mem_iff.mpr hk
  simp only [both,List.cons_append,List.nil_append,List.mem_cons,Prod.mk.injEq] at old
  rcases old with ⟨rfl,rfl,_⟩|⟨rfl,rfl,_⟩|⟨rfl,rfl,_⟩|⟨rfl,rfl,_⟩|tail
  · rwa [fx]
  · rw [fx]; exact fa.symm
  · rwa [fy]
  · rw [fy]; exact fb.symm
  have arc' : (z,w,code k) ∈ G.row j := by
    rw [q]
    exact List.mem_append_right _ (List.mem_map_of_mem (f := arc) tail)
  have hz : z ∈ G.points := (t.row_support j).mem_iff.mp (List.mem_map_of_mem arc')
  have hw : w ∈ G.points := (t.row_support j).mem_iff.mp (List.mem_map_of_mem (disp.reverse arc'))
  rw [fold,fold,ite_eq_left hz,ite_eq_left hw]
  exact edge j arc'

private def union (F : Frame) (y z : Point) : Prop :=
  Connected F F.root z ∨ Connected F y z

private theorem fixed (p : Splice (F.row j) x y a b g h L)
    (q : G.row j = cutEdges j a b L) (P : Point → Prop)
    (old : ∀ ⦃a b : Point⦄, Connected F a b → (P a ↔ P b)) (left : P x) (right : P y)
    {k : Signed.Row} (hk : (z,w,k) ∈ G.row j) : P z ↔ P w := by
  have pa := (old (edge j p.left)).mp left
  have pb := (old (edge j p.right)).mp right
  rw [q] at hk
  rcases List.mem_append.mp hk with e|tail
  · simp only [both,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at e
    rcases e with ⟨rfl,rfl,_⟩|⟨rfl,rfl,_⟩
    · exact iff_of_true pa pb
    · exact iff_of_true pb pa
  obtain ⟨⟨z,w,g⟩,hit,id⟩ := List.mem_map.mp tail
  simp only [arc,Prod.mk.injEq] at id
  obtain ⟨rfl,rfl,_⟩ := id
  exact old (edge j (p.mem_iff.mp (List.mem_append_right _ hit)))

private theorem root_size (d : Displays F m s) (r : Regular F)
    (hr : F.root ∈ F.points) (short : ShortRoot F) (diff : second F ≠ F.root) :
    half F F.root = 2 := by
  have a : T F F.root ∈ F.points ∧ T F F.root ≠ F.root ∧ T F (T F F.root) = F.root :=
    (d.gap_perfect r false).closed hr
  have b : B F F.root ∈ F.points ∧ B F F.root ≠ F.root ∧ B F (B F F.root) = F.root :=
    (d.gap_perfect r true).closed hr
  have t := adjacent r false hr
  have v := adjacent r true hr
  have ne : T F F.root ≠ B F F.root := fun e => diff ((congrArg (B F) e).trans b.2.2)
  have sub : [F.root,T F F.root,B F F.root] ⊆
      F.points.filter (fun x => decide (Connected F F.root x)) := by
    intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    simp only [List.mem_filter,decide_eq_true_eq]
    rcases hz with rfl|rfl|rfl
    · exact ⟨hr,.self _⟩
    · exact ⟨a.1,t⟩
    · exact ⟨b.1,v⟩
  have le : 3 ≤ (F.points.filter (fun x => decide (Connected F F.root x))).length :=
    List.Nodup.length_le_of_subset (by simp [ne,a.2.1.symm,b.2.1.symm]) sub
  rw [←List.countP_eq_length_filter,(cycle_size d r hr).1] at le
  have := short_bound d r hr short
  omega

private theorem half_join {y : Point}
    (s1 : F.points.Perm (second F :: y :: G.points)) (d : Displays F m s) (r : Regular F)
    (e : Displays G n u) (t : Regular G) (fr : F.root ∈ F.points) (gr : G.root ∈ G.points)
    (hy : y ∈ F.points) (out : ¬ Connected F F.root y)
    (two : Connected F F.root (second F)) (size : half F F.root = 2)
    (eq : ∀ z ∈ G.points, Connected G G.root z ↔ union F y z) :
    half G G.root = 1 + half F y := by
  have sum (l : List Point) :
      (l.countP fun z => decide (union F y z)) =
      (l.countP fun z => decide (Connected F F.root z)) +
      (l.countP fun z => decide (Connected F y z)) := by
    induction l with
    | nil => rfl
    | cons z l ih =>
      simp only [List.countP_cons,ih]
      by_cases h : Connected F F.root z
      · have no : ¬ Connected F y z := fun c => out (h.trans c.symm)
        simp [union,h,no]; omega
      simp [union,h,Nat.add_assoc]
  have kept : (G.points.countP fun z => decide (union F y z)) = 2*half G G.root := by
    rw [←(cycle_size e t gr).1]
    exact List.countP_congr fun z hz => by simp [eq z hz]
  have count := sum F.points
  have h₂ : union F y (second F) := .inl two
  have h₃ : union F y y := .inr (.self _)
  rw [(cycle_size d r fr).1,(cycle_size d r hy).1,s1.countP_eq,List.countP_cons,List.countP_cons,kept] at count
  simp only [decide_eq_true_eq,ite_eq_left h₂,ite_eq_left h₃] at count
  omega

/-- A cycle containing either endpoint maps into the new root cycle.
Consequently the number of cycles drops by at least one. -/
private theorem fewer {y : Point} (hy : y ∈ F.points) (out : ¬ Connected F F.root y)
    (root : G.root = F.root) (fr : F.root ∈ F.points) (sub : G.points ⊆ F.points)
    (eq : ∀ z ∈ G.points, Connected G G.root z ↔ union F y z)
    (carry : ∀ ⦃z w⦄, Connected F z w → Connected G (fold G z) (fold G w)) :
    (classes G).length + 1 ≤ (classes F).length := by
  let R (p q : Point → Prop) := ∃ z ∈ F.points, Connected G (fold G z) = p ∧ Connected F z = q
  have le : (classes G).length ≤ ((classes F).erase (Connected F y)).length := by
    apply Deletion.compare R (classes_nodup G)
    · intro p hp
      obtain ⟨z,hz,rfl⟩ := List.mem_map.mp (List.mem_eraseDups.mp hp)
      by_cases e : Connected F z = Connected F y
      · have ne : Connected F F.root ≠ Connected F y := fun h => out ((same_class _ _).mp h)
        have h := (eq z hz).mpr (.inr ((same_class _ _).mp e).symm)
        refine ⟨_,(List.mem_erase_of_ne ne).mpr (classes_mem _ fr),_,fr,?_,rfl⟩
        exact (same_class _ _).mpr (by rw [←root]; unfold fold; split <;> exact h)
      exact ⟨_,(List.mem_erase_of_ne e).mpr (classes_mem _ (sub hz)),_,sub hz,by rw [fold,ite_eq_left hz],rfl⟩
    · rintro p _ p' _ q ⟨z,_,rfl,rfl⟩ ⟨w,_,rfl,e⟩
      exact (same_class _ _).mpr (carry ((same_class _ _).mp e).symm)
  rw [List.length_erase_of_mem (classes_mem _ hy)] at le
  have := List.length_pos_of_mem (classes_mem _ hy)
  omega

/-- The root now consists of precisely the former root and the other
chosen cycle with the two spliced points removed. -/
theorem join (d : Displays F m s) (r : Regular F)
    (w : Proper u) (e : Displays G n u) (t : Regular G)
    (short : ShortRoot F) (hy : z ∈ F.points) (out : ¬ Connected F F.root z)
    (cut : Cut F x y i G D) (ord : (x = second F ∧ y = z) ∨ (x = z ∧ y = second F)) :
    (classes G).length + 1 ≤ (classes F).length ∧ half G G.root = 1 + half F z := by
  obtain ⟨a,b,c,f,g,h,j,k,L,M,up,dn,eq,_⟩ := cut.spec
  have root : G.root = F.root := by rw [eq]
  have top : G.row false = cutEdges false a b L := by rw [eq]; rfl
  have bot : G.row true = cutEdges true c f M := by rw [eq]; rfl
  have perm := point_perm (j := false) up top r t
  have order : F.points.Perm (second F :: z :: G.points) := by
    rcases ord with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact perm
    · exact perm.trans (.swap ..)
  have sub : G.points ⊆ F.points := fun _ h => order.mem_iff.mpr
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h))
  have gr : G.root ∈ G.points :=
    ((auxiliary_support n G.root (show u.1 ≠ [] from Trace.nonempty w.2.1 false)).trans
      (e.top.map Prod.fst)).mem_iff.mp List.mem_cons_self
  have fr : F.root ∈ G.points := root ▸ gr
  have m₂ : second F ∈ F.points := order.mem_iff.mpr List.mem_cons_self
  obtain ⟨off,pair⟩ := List.nodup_cons.mp (order.nodup r.top)
  have miss : second F ∉ G.points := fun h => off (List.mem_cons_of_mem _ h)
  have away : z ∉ G.points := (List.nodup_cons.mp pair).1
  have diff : second F ≠ F.root := fun h => miss (h.symm ▸ fr)
  have first : T F F.root ∈ F.points := ((d.gap_perfect r false).closed (sub fr)).1
  have one : B F (second F) = T F F.root := ((d.gap_perfect r true).closed first).2.2
  have two : Connected F F.root (second F) :=
    (adjacent r false (sub fr)).trans (adjacent r true first)
  have ma : a ∈ G.points ∧ b ∈ G.points := by
    rw [← (t.row_support false).mem_iff,← (t.row_support false).mem_iff,top]
    simp [cutEdges,both]
  have mc : c ∈ G.points ∧ f ∈ G.points := by
    rw [← (t.row_support true).mem_iff,← (t.row_support true).mem_iff,bot]
    simp [cutEdges,both]
  have aq : a = B F F.root ∨ b = B F F.root := by
    rcases ord with ⟨hx,_⟩|⟨_,hy⟩
    · exact .inl ((Splice.partner_of_mem r.top up.left).symm.trans ((congrArg (T F) hx).trans short))
    · exact .inr ((Splice.partner_of_mem r.top up.right).symm.trans ((congrArg (T F) hy).trans short))
  have co : c = T F F.root ∨ f = T F F.root := by
    rcases ord with ⟨hx,_⟩|⟨_,hy⟩
    · exact .inl ((Splice.partner_of_mem r.bottom dn.left).symm.trans ((congrArg (B F) hx).trans one))
    · exact .inr ((Splice.partner_of_mem r.bottom dn.right).symm.trans ((congrArg (B F) hy).trans one))
  have atQ : Connected G G.root (B F F.root) := by
    rw [root]
    apply lift_old (j := true) dn bot r t fr _ rfl
    change B F F.root ∈ G.points
    exact aq.elim (fun h => h ▸ ma.1) (fun h => h ▸ ma.2)
  have atOne : Connected G G.root (T F F.root) := by
    rw [root]
    apply lift_old (j := false) up top r t fr _ rfl
    change T F F.root ∈ G.points
    exact co.elim (fun h => h ▸ mc.1) (fun h => h ▸ mc.2)
  have carry : ∀ ⦃z w⦄, Connected F z w → Connected G (fold G z) (fold G w) := by
    intro z w h
    induction h with
    | self => exact .self _
    | edge hk =>
      rcases List.mem_append.mp hk with a'|b'
      · exact attach (j := false) up top r t e
          (by rcases aq with h|h
              · exact .inl (h.symm ▸ atQ)
              · exact .inr (h.symm ▸ atQ)) a'
      · exact attach (j := true) dn bot r t e
          (by rcases co with h|h
              · exact .inl (h.symm ▸ atOne)
              · exact .inr (h.symm ▸ atOne)) b'
    | symm _ ih => exact ih.symm
    | trans _ _ ih jh => exact ih.trans jh
  have union_old : ∀ ⦃a b⦄, Connected F a b → (union F z a ↔ union F z b) :=
    fun _ _ path => ⟨fun h => h.imp (·.trans path) (·.trans path),
      fun h => h.imp (·.trans path.symm) (·.trans path.symm)⟩
  have ends : union F z x ∧ union F z y := by
    rcases ord with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact ⟨.inl two,.inr (.self _)⟩
    · exact ⟨.inr (.self _),.inl two⟩
  have along : ∀ ⦃a b⦄, Connected G a b → (union F z a ↔ union F z b) := by
    intro a b h
    induction h with
    | self => exact Iff.rfl
    | edge hk =>
      rcases List.mem_append.mp hk with a'|b'
      · exact fixed (j := false) up top _ union_old ends.1 ends.2 a'
      · exact fixed (j := true) dn bot _ union_old ends.1 ends.2 b'
    | symm _ ih => exact ih.symm
    | trans _ _ ih jh => exact ih.trans jh
  have exactly (a) (ha : a ∈ G.points) : Connected G G.root a ↔ union F z a := by
    constructor
    · intro p
      exact (along p).mp (.inl (by rw [root]; exact .self _))
    · rintro (p|p)
      · simpa only [fold,ite_eq_left fr,ite_eq_left ha,root] using carry p
      · simpa only [fold,ite_eq_right away,ite_eq_left ha] using carry p
  exact ⟨fewer hy out root (sub fr) sub exactly carry,
    half_join order d r e t (sub fr) gr hy out two (root_size d r (sub fr) short diff) exactly⟩

/-- n falls by one. The general one-pair lower bound together with
the merger gives the exact new cycle count, hence μ is unchanged.
The new root is too long for the exceptional four-point configuration. -/
theorem parameters {K : Nat} (v : Proper s) (d : Displays F m s) (r : Regular F)
    (w : Proper u) (e : Displays G n u) (t : Regular G)
    (short : ShortRoot F) (hy : z ∈ F.points) (out : ¬ Connected F F.root z)
    (large : 2 ≤ half F z) (cut : Cut F x y i G D)
    (ord : (x = second F ∧ y = z) ∨ (x = z ∧ y = second F))
    (len : u.1.length + 1 = s.1.length) (big : Proper (expandState D u))
    (go : LiftBound K s (expandState D u)) (high : 6 ≤ mu s) :
    cycles u + 1 = cycles s ∧ mu u = mu s ∧ LongRoot G := by
  obtain ⟨less,size⟩ := join d r w e t short hy out cut ord
  rw [←count_classes v d r,←count_classes w e t] at less
  have low := Deletion.expand_mono w big
  rw [←invariant (.edge v big (go.cost v.1))] at low
  have h := mu_eq v.1 v.2.1
  have h' := mu_eq w.1 w.2.1
  have drop : cycles u + 1 = cycles s := by omega
  have same : mu u = mu s := by rw [h,h',←drop,←len]; omega
  refine ⟨drop,same,?_⟩
  intro small
  have gr : G.root ∈ G.points :=
    ((auxiliary_support n G.root (show u.1 ≠ [] from Trace.nonempty w.2.1 false)).trans
      (e.top.map Prod.fst)).mem_iff.mp List.mem_cons_self
  have := short_bound e t gr small
  omega

end Qwe.Rauzy.Seven.ShortMerge
