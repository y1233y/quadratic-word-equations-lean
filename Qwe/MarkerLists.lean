import Qwe.MarkerRoute

/-! Accounting for markers in ordered lists. Every list outside the
contracted support is empty. An insertion can be placed between already
settled markers in their final relative order. -/
namespace Qwe.Rauzy.Markers

variable {A B C : Lists} {ns : List Nat} {i j : Nat} {u v z : Word} {x y : Token}

def domain (ns : List Nat) (A : Lists) := ∀ i, i ∉ ns → A i = []
def mass (ns : List Nat) (A : Lists) := (ns.flatMap A).length
def ids (ns : List Nat) (A : Lists) := (ns.flatMap A).map Prod.fst
def Clean (ns : List Nat) (A : Lists) := domain ns A ∧ (ids ns A).Nodup
def join (A B : Lists) : Lists := fun i => A i ++ B i

theorem mass_set (nd : ns.Nodup) (hi : i ∈ ns) (w : Word) :
    mass ns (setL A i w) + (A i).length = mass ns A + w.length := by
  obtain ⟨l,r,eq⟩ := List.mem_iff_append.mp hi
  have p : ns.Perm (i::(l ++ r)) := eq.symm ▸ List.perm_middle
  have fresh := (List.nodup_cons.mp (p.nodup nd)).1
  have same : (l ++ r).flatMap (setL A i w) = (l ++ r).flatMap A := by
    rw [List.flatMap_def,List.flatMap_def]
    apply congrArg List.flatten
    apply List.map_congr_left
    intro j m
    exact setL_other (j := j) (i := i) (fun e => fresh (e ▸ m)) _ _
  rw [mass,mass,(p.flatMap_right (setL A i w)).length_eq,(p.flatMap_right A).length_eq,
    List.flatMap_cons,List.flatMap_cons,same,setL_same,List.length_append,List.length_append]
  omega

theorem row_bound (hi : i ∈ ns) : (A i).length ≤ mass ns A := by
  obtain ⟨l,r,rfl⟩ := List.mem_iff_append.mp hi
  simp only [mass,List.flatMap_append,List.flatMap_cons,List.length_append]
  omega

theorem join_mass (ns : List Nat) (A B : Lists) :
    mass ns (join A B) = mass ns A + mass ns B := by
  induction ns with
  | nil => rfl
  | cons i ns ih =>
    unfold mass at *
    simp only [List.flatMap_cons,List.length_append,ih,join]
    omega

theorem mass_eq (sub : ∀ i, (A i).Sublist (B i)) (eq : mass ns A = mass ns B)
    (i : Nat) (hi : i ∈ ns) : A i = B i := by
  have mono (l : List Nat) : mass l A ≤ mass l B := by
    induction l with
    | nil => exact Nat.le_refl _
    | cons a l ih =>
      simpa only [mass,List.flatMap_cons,List.length_append] using
        Nat.add_le_add (sub a).length_le ih
  obtain ⟨l,r,rfl⟩ := List.mem_iff_append.mp hi
  have h := mono l
  have k := mono r
  apply (sub i).eq_of_length
  simp only [mass,List.flatMap_cons,List.flatMap_append,List.length_append] at h k eq
  have := (sub i).length_le
  omega

theorem Slot.perm (h : Slot u x z) : z.Perm (x::u) := by
  obtain ⟨l,r,rfl,rfl⟩ := h
  exact List.perm_middle

theorem Slot.sub (h : Slot u x z) : u.Sublist z := by
  obtain ⟨l,r,rfl,rfl⟩ := h
  exact (List.Sublist.refl _).middle _

theorem Slot.extend (h : Slot u x z) (l : Word) : Slot (l ++ u) x (l ++ z) := by
  obtain ⟨p,q,rfl,rfl⟩ := h
  exact ⟨l ++ p,q,by simp,by simp⟩

theorem Slot.length (h : Slot u x z) : z.length = u.length+1 := h.perm.length_eq

theorem place (h : u.Sublist v) (hx : x ∈ v) (miss : x ∉ u) :
    ∃ z, Slot u x z ∧ z.Sublist v := by
  obtain ⟨l,r,rfl⟩ := List.mem_iff_append.mp hx
  obtain ⟨p,q,rfl,a,b⟩ := List.sublist_append_iff.mp h
  have e : q.Sublist r := by
    rcases List.sublist_cons_iff.mp b with m | ⟨z,eq,_⟩
    · exact m
    · exact False.elim (miss (by simp [eq]))
  exact ⟨p ++ x::q,⟨p,q,rfl,rfl⟩,a.append (e.cons_cons _)⟩

theorem support (d : domain ns A) (h : x ∈ A i) : i ∈ ns := by
  by_cases pos : i ∈ ns
  · exact pos
  · rw [d _ pos] at h; contradiction

theorem flat_set (B : Lists) (fresh : i ∉ ns) (w : Word) :
    ns.flatMap (setL B i w) = ns.flatMap B := by
  rw [List.flatMap_def,List.flatMap_def]
  apply congrArg List.flatten
  apply List.map_congr_left
  intro j mem
  exact setL_other (j := j) (i := i) (fun e => fresh (e ▸ mem)) _ _

theorem move_front (nd : ns.Nodup) (hi : i ∈ ns) :
    ∃ r, i ∉ r ∧ (∀ j ∈ ns, j ≠ i → j ∈ r) ∧
      ∀ B : Lists, (ids ns B).Perm ((B i).map Prod.fst ++ ids r B) := by
  obtain ⟨l,r,eq⟩ := List.mem_iff_append.mp hi
  have p : ns.Perm (i::(l ++ r)) := eq.symm ▸ List.perm_middle
  refine ⟨l++r,(List.nodup_cons.mp (p.nodup nd)).1,?_,?_⟩
  · intro j m ne
    exact (List.mem_cons.mp (p.mem_iff.mp m)).resolve_left ne
  · intro B
    simpa only [ids,List.flatMap_cons,List.map_append] using (p.flatMap_right B).map Prod.fst

theorem pop_ids (nd : ns.Nodup) (hi : i ∈ ns) (h : Slot (B i) x z) :
    (ids ns (setL B i z)).Perm (x.1 :: ids ns B) := by
  obtain ⟨r,fr,_,ord⟩ := move_front nd hi
  apply (ord _).trans
  rw [setL_same,show ids r (setL B i z) = ids r B by rw [ids,ids,flat_set _ fr]]
  apply ((h.perm.map Prod.fst).append_right _).trans
  exact (ord B).symm.cons _

theorem domain.set {w : Word} (d : domain ns A) (hi : i ∈ ns) : domain ns (setL A i w) := by
  intro j hj
  rw [setL_other (show j ≠ i from fun e => hj (e.symm ▸ hi)),d _ hj]

theorem domain.join (h : domain ns A) (g : domain ns B) : domain ns (Markers.join A B) := by
  intro i hi
  simp [Markers.join,h _ hi,g _ hi]

theorem id_mem (hi : i ∈ ns) (m : x ∈ A i) : x.1 ∈ ids ns A :=
  List.mem_map.mpr ⟨x,List.mem_flatMap.mpr ⟨i,hi,m⟩,rfl⟩

end Qwe.Rauzy.Markers
