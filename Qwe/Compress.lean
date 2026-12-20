import Qwe.Front

/-!
# Passing rootedness to the contracted matching (§4.3)

Extend an invariant on the compressed ports to the full letter pairing.
An explicit link retains its original truth value. An interior link is
owned by a unique slot and takes the common value of its two ends.
-/

namespace Qwe.Dual
variable {g : Val} {b : Bool} {w : Spell} {m : List Face} {xs : List Nat}

private theorem owner {X Y : Type} {f : X → List Y} {l : List X}
    (uniq : (l.flatMap f).Nodup) {x y : X} {z : Y}
    (hx : x ∈ l) (hy : y ∈ l) (ix : z ∈ f x) (iy : z ∈ f y) : x = y := by
  induction l with
  | nil => cases hx
  | cons a l ih =>
    rw [List.flatMap_cons,List.nodup_append] at uniq
    rcases List.mem_cons.mp hx with rfl | tx
    · rcases List.mem_cons.mp hy with rfl | hy
      · rfl
      · exact False.elim (uniq.2.2 z ix z (List.mem_flatMap.mpr ⟨_,hy,iy⟩) rfl)
    rcases List.mem_cons.mp hy with rfl | hy
    · exact False.elim (uniq.2.2 z iy z (List.mem_flatMap.mpr ⟨_,tx,ix⟩) rfl)
    exact ih uniq.2.1 tx hy

private theorem shift_injective {i j : Link} (h : push b i = push b j) : i = j := by
  cases b <;> rcases i with ⟨x,k⟩ <;> rcases j with ⟨y,l⟩ <;>
    simpa [push] using h

private theorem separated (b : Bool) (x : Nat) {i : Link} (m : i ∈ internals g xs) :
    push b i ≠ explicit g b x := by
  obtain ⟨y,_,e⟩ := List.mem_flatMap.mp m
  obtain ⟨k,h,rfl⟩ := List.mem_map.mp e
  have lt := List.mem_range.mp h
  intro equal
  have eq : y = x := congrArg Prod.fst equal
  subst y
  cases b <;> simp [push,explicit] at equal
  omega

private def ids (w : Spell) (v : Face) := (phrase w v.1).map Prod.fst

private def extendTo (g : Val) (b : Bool) (w : Spell) (m : List Face) (F : Occ → Prop) :
    LP → Prop
  | .inl _ => True
  | .inr (j,_) =>
    (∀ x, explicit g b x = j → F (.inr (x,false))) ∧
    (∀ v ∈ m, ∀ i ∈ ids w v, push b i = j → F v.2.1)

private theorem on_outer (F : Occ → Prop)
    (constants : ∀ a, F (.inl a))
    (links : ∀ x, F (.inr (x,false)) ↔ F (.inr (x,true)))
    (lab : (m.flatMap (ids w)).Perm (internals g xs)) (b : Bool) (u : Occ) :
    extendTo g b w m F (outer g b u) ↔ F u := by
  rcases u with c | ⟨x,d⟩
  · exact iff_of_true trivial (constants c)
  have equiv : F (.inr (x,false)) ↔ F (.inr (x,d)) := by
    cases d
    · exact Iff.rfl
    · exact links x
  rw [← equiv,outer,extendTo]
  constructor
  · exact fun h => h.1 x rfl
  intro h
  constructor
  · intro y e
    have e' : y = x := congrArg Prod.fst e
    exact e'.symm ▸ h
  · intro v hv i hi eq
    exact False.elim (separated b x (lab.mem_iff.mp (List.mem_flatMap.mpr ⟨v,hv,hi⟩)) eq)

private theorem on_inner (F : Occ → Prop) {v : Face} {i : Link}
    (lab : (m.flatMap (ids w)).Perm (internals g xs)) (distinct : (internals g xs).Nodup)
    (hv : v ∈ m) (hi : i ∈ ids w v) (b d : Bool) :
    extendTo g b w m F (.inr (push b i,d)) ↔ F v.2.1 := by
  rw [extendTo]
  constructor
  · exact fun h => h.2 v hv i hi rfl
  intro h
  constructor
  · intro x eq
    exact False.elim (separated b x (lab.mem_iff.mp (List.mem_flatMap.mpr ⟨v,hv,hi⟩)) eq.symm)
  · intro u hu j hj eq
    have e := shift_injective eq
    subst j
    have same := owner (lab.symm.nodup distinct) hu hv hj hi
    exact same.symm ▸ h


private theorem along {a c : LP} {P : Prop} {G : LP → Prop} (u : List (Link × Bool))
    (left : G a ↔ P) (right : G c ↔ P)
    (middle : ∀ i ∈ u.map Prod.fst, ∀ d, G (.inr (push b i,d)) ↔ P) :
    ∀ e ∈ adj a (moveLetters b u) c, G e.1 ↔ G e.2 := by
  induction u generalizing a with
  | nil =>
    intro e he
    have eq := List.mem_singleton.mp he
    subst e
    exact left.trans right.symm
  | cons j u ih =>
    rcases j with ⟨i,d⟩
    have val := middle i (List.mem_cons_self ..)
    intro e he
    change e ∈ (a,.inr (push b i,d)) ::
      adj (.inr (push b i,!d)) (moveLetters b u) c at he
    rcases List.mem_cons.mp he with rfl | mt
    · exact left.trans (val d).symm
    · exact ih (val (!d)) (fun j m => middle j (List.mem_cons_of_mem _ m)) e mt

private theorem endpoints (a c : LP) (u : List (Link × Bool)) :
    a ∈ ports (adj a u c) ∧ c ∈ ports (adj a u c) := by
  induction u generalizing a with
  | nil => simp [ports,adj]
  | cons j u ih =>
    rcases j with ⟨i,d⟩
    exact ⟨List.mem_cons_self ..,List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ (ih (.inr (i,!d))).2)⟩

private theorem outer_mem {p : Occ} (hp : p ∈ ports (m.map Prod.snd)) :
    outer g b p ∈ ports (m.flatMap (inflate g b w)) := by
  obtain ⟨q,mq,e⟩ := List.mem_flatMap.mp hp
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp mq
  have both := endpoints (outer g b v.2.1) (outer g b v.2.2) (moveLetters b (phrase w v.1))
  have h : outer g b p ∈ ports (inflate g b w v) := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at e
    rcases e with rfl | rfl
    · exact both.1
    · exact both.2
  obtain ⟨t,mt,pt⟩ := List.mem_flatMap.mp h
  exact List.mem_flatMap.mpr ⟨t,List.mem_flatMap.mpr ⟨v,hv,mt⟩,pt⟩

/-- Rootedness descends through a contraction of slots. No assumptions
on the number of occurrences of explicit links are required here. -/
theorem compress_root_of_internals
    (labels : ((m.flatMap (fun v => phrase w v.1)).map Prod.fst).Perm (internals g xs))
    (distinct : (internals g xs).Nodup)
    (root : Rooted (m.flatMap (inflate g b w))) : Rooted (m.map Prod.snd) := by
  rw [List.map_flatMap] at labels
  change (m.flatMap (ids w)).Perm (internals g xs) at labels
  intro F constants links faces p hp
  have outside := on_outer F constants links labels b
  let G := extendTo g b w m F
  have agrees : ∀ e ∈ m.flatMap (inflate g b w), G e.1 ↔ G e.2 := by
    intro e he
    obtain ⟨v,hv,j⟩ := List.mem_flatMap.mp he
    have mate : F v.2.1 ↔ F v.2.2 := faces _ (List.mem_map_of_mem hv)
    exact along (phrase w v.1) (outside v.2.1) ((outside v.2.2).trans mate.symm)
      (fun _ h => on_inner F labels distinct hv h b) e j
  exact (outside p).mp (root G (fun _ => trivial) (fun _ => Iff.rfl) agrees _ (outer_mem hp))

theorem compress_root {cs : List CTag}
    (_inc : (ports (m.map Prod.snd)).Perm (collection cs xs))
    (_ne : ∀ x ∈ xs, g x ≠ [])
    (labels : ((m.flatMap (fun v => phrase w v.1)).map Prod.fst).Perm (internals g xs))
    (distinct : (internals g xs).Nodup)
    (root : Rooted (m.flatMap (inflate g b w))) : Rooted (m.map Prod.snd) := by
  exact compress_root_of_internals labels distinct root

end Qwe.Dual
