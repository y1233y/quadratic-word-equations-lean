import Qwe.Front

/-!
# Letter matching (§4.1)

Project a port of an expanded tagged row to its untagged position.
The two occurrence bits of a variable position are identified and the
tags on constant places are forgotten. Anchored reachability lifts to
the signed-port version because all constant places are roots.
-/
namespace Qwe.Dual

namespace Letter

def project (g : Val) : LP → Anchors.Node
  | .inl c => (c.1,none)
  | .inr ((x,j),b) => (colour g (.inr ((x,j),b)),some (x,j))

theorem proj_letter (g : Val) (a : Occ) :
    (letters g a).map (project g) = Anchors.nodes g (untag a) := by
  rcases a with c | ⟨x,b⟩
  · rfl
  · simp only [letters,ins,dots,len,untag,Anchors.nodes]
    apply List.ext_getElem
    · simp
    · intro i hi _
      have lt : i < (g x).length := by simpa using hi
      simp [List.getElem_zipIdx,project,colour,List.getElem?_eq_getElem lt]

theorem proj_lr (g : Val) (u : List Occ) :
    (lr g u).map (project g) = Anchors.row g (u.map untag) := by
  simp only [lr,List.map_flatMap,proj_letter,Anchors.row,List.flatMap_map]

theorem colours (g : Val) (u : List Occ) :
    (lr g u).map (colour g) = eval g (u.map untag) := by
  rw [← Anchors.letters, ← proj_lr, List.map_map]
  apply List.map_congr_left
  rintro (c | ⟨⟨x,j⟩,b⟩) _ <;> rfl

theorem length_eq {g : Val} {u v : List Occ}
    (eq : eval g (u.map untag) = eval g (v.map untag)) :
    (lr g u).length = (lr g v).length := by
  rw [← colours,← colours] at eq
  simpa using congrArg List.length eq

private theorem agree (g : Val) {u v : List LP} {p : LP × LP}
    (h : u.map (colour g) = v.map (colour g)) (m : p ∈ u.zip v) :
    colour g p.1 = colour g p.2 := by
  induction u generalizing v with
  | nil => simp at m
  | cons a u ih =>
    cases v with
    | nil => simp at m
    | cons b v =>
      simp only [List.map_cons,List.cons.injEq] at h
      rcases List.mem_cons.mp m with rfl | mt
      · exact h.1
      · exact ih h.2 mt

theorem colours_match {g : Val} {r : Rows} (ok : soundRows g r)
    (p : LP × LP) (m : p ∈ matchRows (lr g) r) :
    colour g p.1 = colour g p.2 := by
  obtain ⟨e,me,mz⟩ := List.mem_flatMap.mp m
  apply agree _ _ mz
  rw [colours,colours]
  exact (ok e me).2.2.2

private theorem liftEdge {r : Rows} {g : Val} {a b : Anchors.Node}
    (e : Anchors.Edge (forget r) g a b) :
    ∃ p ∈ matchRows (lr g) r, project g p.1 = a ∧ project g p.2 = b := by
  obtain ⟨f,mf,me⟩ := e
  obtain ⟨⟨u,v⟩,h,rfl⟩ := List.mem_map.mp mf
  change (a,b) ∈ (Anchors.row g (u.map untag)).zip (Anchors.row g (v.map untag)) at me
  rw [← proj_lr, ← proj_lr, List.zip_map] at me
  obtain ⟨⟨p,q⟩,hp,eq⟩ := List.mem_map.mp me
  exact ⟨(p,q),List.mem_flatMap.mpr ⟨_,h,hp⟩,congrArg Prod.fst eq,congrArg Prod.snd eq⟩

variable {r : Rows} {g : Val} {F : LP → Prop}

private theorem fibre (hc : ∀ c, F (.inl c))
    (hv : ∀ l, F (.inr (l,false)) ↔ F (.inr (l,true)))
    {p q : LP} (eq : project g p = project g q) (hp : F p) : F q := by
  rcases q with c | ⟨⟨x,j⟩,b⟩
  · exact hc _
  rcases p with d | ⟨⟨y,i⟩,a⟩
  · simp [project] at eq
  · simp only [project,Prod.mk.injEq,Option.some.injEq] at eq
    obtain ⟨_,rfl,rfl⟩ := eq
    cases a <;> cases b
    · exact hp
    · exact (hv _).mp hp
    · exact (hv _).mpr hp
    · exact hp

private theorem rooted_project (hc : ∀ c, F (.inl c))
    (hv : ∀ l, F (.inr (l,false)) ↔ F (.inr (l,true)))
    (he : ∀ p ∈ matchRows (lr g) r, F p.1 ↔ F p.2)
    {n : Anchors.Node} (ha : Anchors.Anchored (forget r) g n)
    (p : LP) (eq : project g p = n) : F p := by
  induction ha generalizing p with
  | constant a => exact fibre hc hv (p := .inl (a,0)) eq.symm (hc _)
  | forward edge _ ih =>
    obtain ⟨t,mt,ea,eb⟩ := liftEdge edge
    exact fibre hc hv (eb.trans eq.symm) ((he _ mt).mp (ih _ ea))
  | backward edge _ ih =>
    obtain ⟨t,mt,ea,eb⟩ := liftEdge edge
    exact fibre hc hv (ea.trans eq.symm) ((he _ mt).mpr (ih _ eb))

end Letter

theorem letters_spec {g : Val} {r : Rows} (ok : soundRows g r)
    (ha : ∀ e ∈ forget r,
      (∀ a ∈ Anchors.row g e.1, Anchors.Anchored (forget r) g a) ∧
      (∀ a ∈ Anchors.row g e.2, Anchors.Anchored (forget r) g a)) :
    Rooted (matchRows (lr g) r) ∧
      (∀ p ∈ matchRows (lr g) r, colour g p.1 = colour g p.2) := by
  refine ⟨?_, Letter.colours_match ok⟩
  intro F hc hv he p mp
  apply Letter.rooted_project hc hv he (n := Letter.project g p) _ p rfl
  obtain ⟨⟨a,b⟩,m,ab⟩ := List.mem_flatMap.mp mp
  obtain ⟨⟨u,v⟩,muv,mab⟩ := List.mem_flatMap.mp m
  have mf : (u.map untag,v.map untag) ∈ forget r := List.mem_map.mpr ⟨_,muv,rfl⟩
  obtain ⟨hu,hv⟩ := ha _ mf
  have hzip : (a,b) ∈ (lr g u).zip (lr g v) := mab
  obtain ⟨am,bm⟩ := List.of_mem_zip hzip
  have hp : p ∈ [a,b] := ab
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl | rfl
  · apply hu
    rw [← Letter.proj_lr]
    exact List.mem_map_of_mem am
  · apply hv
    rw [← Letter.proj_lr]
    exact List.mem_map_of_mem bm

end Qwe.Dual
