import Qwe.Lift

/-! The same gap expansion can be applied at both ends of an
equivalence. First change just the retained names. Validity of the
expanded target makes this map injective on the expanded support,
so a finite sequence of transpositions extends it to a permutation. -/
namespace Qwe.Rauzy

namespace Lift

private def transpose (i j x : Nat) := if x = i then j else if x = j then i else x

private theorem twice (i j x : Nat) : transpose i j (transpose i j x) = x := by
  by_cases h : x = i
  · subst x
    by_cases e : j = i <;> simp [transpose,e]
  by_cases e : x = j
  · subst x; simp [transpose,h]
  simp [transpose,h,e]

private theorem complete {l : List Nat} {g : Nat → Nat} (nd : l.Nodup)
    (fresh : (l.map g).Nodup) :
    ∃ f : Nat → Nat, (∀ i j, f i = f j → i = j) ∧ (∀ j, ∃ i, f i = j) ∧
      ∀ i ∈ l, f i = g i := by
  induction l with
  | nil => exact ⟨id,fun _ _ e => e,fun i => ⟨i,rfl⟩,by simp⟩
  | cons i l ih =>
    obtain ⟨a,old⟩ := List.nodup_cons.mp nd
    obtain ⟨b,new⟩ := List.nodup_cons.mp fresh
    obtain ⟨f,inj,sur,agree⟩ := ih old new
    let t := transpose (f i) (g i)
    have inv (x : Nat) : t (t x) = x := twice _ _ _
    refine ⟨t ∘ f,fun x y e => inj x y
      ((inv _).symm.trans ((congrArg t e).trans (inv _))),?_,?_⟩
    · intro y
      obtain ⟨x,h⟩ := sur (t y)
      exact ⟨x,(congrArg t h).trans (inv _)⟩
    · intro x m
      rcases List.mem_cons.mp m with rfl|hit
      · simp [t,transpose]
      · have ne : f x ≠ f i := fun e => a ((inj _ _ e) ▸ hit)
        have diff : f x ≠ g i := fun e => b (List.mem_map.mpr ⟨x,hit,(agree _ hit).symm.trans e⟩)
        exact (show t (f x) = f x by simp [t,transpose,ne,diff]).trans (agree x hit)

variable {s t : State} {d : Expansion} {u : Row} {x y : Cell}

theorem hidden_free (nd : (names (expandRow d u)).Nodup) (m : x ∈ u)
    (h : y ∈ (d.fill x.gap).hidden) : y.name ∉ names u := by
  obtain ⟨l,r,rfl⟩ := List.mem_iff_append.mp m
  rw [expandRow_append,expandRow_cons] at nd
  have cat (a b : Row) : names (a ++ b) = names a ++ names b := List.map_append
  rw [cat,cat] at nd
  obtain ⟨_,tail,cross⟩ := List.nodup_append.mp nd
  have mem : y.name ∈ names (enlarge d x) := List.mem_map_of_mem (List.mem_cons_of_mem _ h)
  intro hit
  rw [cat,show names (x::r) = x.name :: names r from rfl,List.mem_append,List.mem_cons] at hit
  rcases hit with left|same|right
  · exact cross _ (names_expandRow d l left) _ (List.mem_append_left _ mem) rfl
  · have first := (List.nodup_append.mp tail).1
    exact (List.nodup_cons.mp first).1 (List.mem_map.mpr ⟨y,h,same⟩)
  · exact (List.nodup_append.mp tail).2.2 _ mem _ (names_expandRow d r right) rfl

theorem local_equiv {f : Nat → Nat} {b : Nat → Bool} (v : Valid s)
    (w : Valid (rename f b s)) : Equivalent s (rename f b s) := by
  have nd := w.1
  change (names (s.1.map (paint f b))).Nodup at nd
  rw [names_paint] at nd
  obtain ⟨g,inj,sur,agree⟩ := complete v.1 nd
  have row (u : Row) (sub : names u ⊆ names s.1) : u.map (paint g b) = u.map (paint f b) := by
    apply List.map_congr_left
    intro x m
    simp [paint,agree _ (sub (List.mem_map_of_mem m))]
  exact ⟨g,b,inj,sur,Prod.ext (row _ (List.Subset.refl _)) (row _ v.2.symm.subset)⟩

end Lift

theorem Equivalent.expand {s t : State} {d : Expansion} (e : Equivalent s t)
    (v : Valid s) (big : Valid (expandState d s)) (big' : Valid (expandState d t)) :
    Equivalent (expandState d s) (expandState d t) := by
  obtain ⟨f,b,_,_,rfl⟩ := e
  let g i := if i ∈ names s.1 then f i else i
  let c i := if i ∈ names s.1 then b i else false
  have row (u : Row) (p : (names u).Perm (names s.1)) (nd : (names (expandRow d u)).Nodup) :
      (expandRow d u).map (paint g c) = expandRow d (u.map (paint f b)) := by
    unfold expandRow
    rw [List.map_flatMap,List.flatMap_map]
    rw [List.flatMap_def,List.flatMap_def]
    apply congrArg List.flatten
    apply List.map_congr_left
    intro x hx
    have mx : x.name ∈ names s.1 := p.mem_iff.mp (List.mem_map_of_mem hx)
    have fixed : (d.fill x.gap).hidden.map (paint g c) = (d.fill x.gap).hidden := by
      apply Eq.trans _ (List.map_id _)
      apply List.map_congr_left
      intro y hy
      have free : y.name ∉ names s.1 :=
        fun h => Lift.hidden_free nd hx hy (p.mem_iff.mpr h)
      simp [paint,g,c,free]
    rw [enlarge,List.map_cons,fixed]
    simp [enlarge,paint,g,c,mx]
  have eq : rename g c (expandState d s) = expandState d (rename f b s) :=
    Prod.ext (row _ .rfl big.1) (row _ v.2.symm (big.2.nodup big.1))
  rw [←eq]
  exact Lift.local_equiv big (by rwa [eq])

theorem Cost.expand {s t : State} {d : Expansion} {k : Nat} (h : Cost k s t)
    (v : Valid s) (big : Valid (expandState d s)) (big' : Valid (expandState d t)) :
    Cost k (expandState d s) (expandState d t) := by
  obtain ⟨as,u,p,e,le⟩ := h
  obtain ⟨bs,q,eq,_,_⟩ := p.lift d big
  exact ⟨bs,_,q,e.expand (p.valid v) (q.valid big) big',by rwa [eq]⟩

end Qwe.Rauzy
