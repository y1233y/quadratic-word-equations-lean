import Qwe.ShuffleContract

/-! The inverse of a full interval in a canonical expansion. Decode signed
markers through their two readings. No gap labels need to be injective. -/
namespace Qwe.Rauzy.Shuffle
open Chains
open Markers (Lists Dart Batch)

variable (top bottom : Nat → Signed.Row) {M : Marker} {s t : State}
  {A : Lists} {as : List Act} {a : Act}

theorem marked_seq {x : Cell} {ns : List Nat}
    (yes : ∀ i ∈ Markers.ids ns A, ∀ b e,
      M b (Distribution.directed (if b then bottom else top) (i,e)))
    (mem : x.name ∈ ns) : Marked M (seq top bottom A x) := by
  intro z hz
  have one (b : Bool) : M b (if b then z.bottom else z.top) := by
    have incl : (if b then z.bottom else z.top) ∈ Strand.gaps b (seq top bottom A x) :=
      List.mem_map_of_mem hz
    rw [readings] at incl
    obtain ⟨⟨i,e⟩,him,he⟩ := List.mem_map.mp incl
    have hi : i ∈ Markers.ids ns A := by
      have q : i ∈ (orient x.sign (A x.name)).map Prod.fst :=
        List.mem_map_of_mem him
      have r : i ∈ (A x.name).map Prod.fst := by
        cases eq : x.sign <;> simpa [orient,eq,Signed.bar,List.map_map,List.map_reverse,
          Function.comp_def] using q
      obtain ⟨m,h,h'⟩ := List.mem_map.mp r
      exact List.mem_map.mpr ⟨m,List.mem_flatMap.mpr ⟨x.name,mem,h⟩,h'⟩
    rw [←he]
    exact yes i hi b e
  exact ⟨one false,one true⟩

private theorem top_decode (v : Valid s) (ds : Distinct s) (clean : Markers.Clean (names s.1) A)
    (yes : ∀ i ∈ Markers.ids (names s.1) A, ∀ b e,
      M b (Distribution.directed (if b then bottom else top) (i,e)))
    (no : ∀ b, ∀ x ∈ Markers.head s b, ¬ M b x.gap)
    (h : Interval M ((cards top bottom A).expand s) as a t) (it : Irred t)
    (bit : a.1 = false) :
    ∃ u B, Move s (step s false) u ∧ Batch s (step s false) A B ∧
      Proper u ∧ Markers.Clean (names u.1) B ∧ Equivalent t ((cards top bottom B).expand u) := by
  obtain ⟨c,rfl⟩ := Board.of_distinct v ds
  let D := cards top bottom A
  have vd : D.Disjoint c.input.1 := Distribution.Unique.disjoint top bottom clean.2 v.1
  have val := D.valid v vd
  have vt := h.path.valid val
  have good : Good M (c.layout D) (seq top bottom A c.x) (seq top bottom A c.y) :=
    ⟨marked_seq top bottom yes List.mem_cons_self,
      marked_seq top bottom yes (v.2.mem_iff.mpr List.mem_cons_self),
      no false c.x List.mem_cons_self,no true c.y List.mem_cons_self⟩
  rw [c.expand_input] at h val
  obtain ⟨d,r,plan,eq⟩ := h.decode good val
  rw [bit] at plan eq
  rw [←c.expand_output D r d v] at eq
  subst t
  have model := (c.changeDeck D r d).model (s := c.output)
    ((c.changeDeck D r d).disjoint_of_expanded vt)
  have ir := model.contract_irred it
  have turn := c.move ir
  obtain ⟨B,batch,x,y,same⟩ := c.batch top bottom plan
  have vb := (batch.control v ds clean).1
  have next := turn.valid v
  have nd := Distribution.Unique.disjoint (u := c.output.1) (lists := B)
    top bottom vb.2 next.1
  exact ⟨_,_,turn,batch,⟨next,turn.distinct,ir⟩,vb,c.step_equiv next vt nd x y same⟩


def opposite (M : Marker) : Marker := fun b g => M (!b) g

theorem across_swap (M : Marker) (s : State) (b : Bool) :
    Across (opposite M) s.swap (!b) ↔ Across M s b := by
  cases b <;> rfl

theorem Before.swap (h : Before M s as t) :
    ∃ bs, Before (opposite M) s.swap bs t.swap := by
  induction h with
  | nil => exact ⟨[],.nil _⟩
  | @cons s u t a as cross m _ ih =>
    obtain ⟨bs,r⟩ := ih
    exact ⟨step s.swap (!a.1)::bs,.cons ((across_swap ..).mpr cross) ⟨mirror_move m,rfl⟩ r⟩

theorem Interval.swap (h : Interval M s as a t) :
    ∃ bs b, Interval (opposite M) s.swap bs b t.swap ∧ b.1 = !a.1 := by
  obtain ⟨u,i,n,m⟩ := h
  obtain ⟨bs,r⟩ := i.swap
  exact ⟨bs,step u.swap (!a.1),
    ⟨_,r,fun h => n ((across_swap ..).mp h),⟨mirror_move m,rfl⟩⟩,rfl⟩

private theorem irred_mirror (v : Valid t) (i : Irred t) : Irred t.swap := by
  have len : t.1.length = t.2.length := by simpa [names] using v.2.length_eq
  exact fun k pos le p => i k pos (by rw [len]; exact le) p.symm

theorem decode (v : Proper s) (clean : Markers.Clean (names s.1) A)
    (yes : ∀ i ∈ Markers.ids (names s.1) A, ∀ b e,
      M b (Distribution.directed (if b then bottom else top) (i,e)))
    (no : ∀ b, ∀ x ∈ Markers.head s b, ¬ M b x.gap)
    (h : Interval M ((cards top bottom A).expand s) as a t) (it : Irred t) :
    ∃ u B, Move s (step s a.1) u ∧ Batch s (step s a.1) A B ∧
      Proper u ∧ Markers.Clean (names u.1) B ∧ Equivalent t ((cards top bottom B).expand u) := by
  cases bit : a.1
  · exact top_decode top bottom v.1 v.2.1 clean yes no h it bit
  · have vd : (cards top bottom A).Disjoint s.1 :=
      Distribution.Unique.disjoint top bottom clean.2 v.1.1
    have vt := h.path.valid ((cards top bottom A).valid v.1 vd)
    have vs : Valid s.swap := ⟨v.1.2.nodup v.1.1,v.1.2.symm⟩
    have ds : Distinct s.swap := by
      obtain ⟨i,j,p,q,h,g,d⟩ := v.2.1
      exact ⟨j,i,q,p,g,h,d.symm⟩
    obtain ⟨bs,b,sw,eb⟩ := h.swap
    rw [swap_expand] at sw
    rw [bit] at eb
    have yes' : ∀ i ∈ Markers.ids (names s.swap.1) A, ∀ b e,
        opposite M b (Distribution.directed (if b then top else bottom) (i,e)) := by
      intro i hi j e
      have mem := ((v.1.2.flatMap_right A).map Prod.fst).mem_iff.mpr hi
      cases j
      · exact yes i mem true e
      · exact yes i mem false e
    have no' : ∀ b, ∀ x ∈ Markers.head s.swap b, ¬ opposite M b x.gap := by
      intro j
      cases j
      · exact no true
      · exact no false
    obtain ⟨u,B,m,g,q,z,e⟩ := top_decode bottom top vs ds (clean.perm v.1.2) yes' no'
      sw (irred_mirror vt it) eb
    have mt : Move s (step s true) u.swap := ⟨mirror_move m,rfl⟩
    have same : Dart s (step s true) = Dart s.swap (step s.swap false) := rfl
    have batch : Batch s (step s true) A B := by
      unfold Batch
      rw [same]
      exact g
    have eq : Equivalent t (((cards bottom top B).expand u).swap) := by
      obtain ⟨f,d,i,j,he⟩ := e
      exact ⟨f,d,i,j,congrArg Prod.swap he⟩
    rw [swap_expand] at eq
    exact ⟨_,_,mt,batch,⟨mt.valid v.1,mt.distinct,irred_mirror q.1 q.2.2⟩,z.perm q.1.2,eq⟩

end Qwe.Rauzy.Shuffle
