import Qwe.NearAdjust
/-! Marker transport through a signed relabelling. Changing a reference
direction reverses both the order and the directions of its markers.
The list on the return path may be prescribed at its destination. -/
namespace Qwe.Rauzy.Near
open Marked Markers Chains Chains.Distribution Shuffle
variable {s t : State} {M : Kit} {X Y : Lists} {L : List Nat} {k : Nat}

theorem Fits.perm (h : Fits s L X) (p : (names s.1).Perm (names t.1)) : Fits t L X :=
  ⟨h.1.perm p,((p.symm.flatMap_right X).map Prod.fst).trans h.2⟩

def recode (D : Deck) (f : Nat → Nat) (g : Nat → Bool) : Deck :=
  let a := fun i => Strand.face ⟨D.links (f i),D.last (f i)⟩ (g i)
  ⟨fun i => (a i).ps,fun i => (a i).last⟩

theorem recode_read (D : Deck) (f : Nat → Nat) (g : Nat → Bool) (b : Bool) (x : Cell) :
    (recode D f g).read b x = D.read b (paint f g x) := by
  let a : Strand := ⟨D.links (f x.name),D.last (f x.name)⟩
  change (a.face (g x.name)).raw b x.sign x.gap = a.raw b (x.sign != g x.name) x.gap
  rw [Strand.face_read]
  cases x.sign <;> cases g x.name <;> rfl

theorem recode_eq (D : Deck) (s : State) (f : Nat → Nat) (g : Nat → Bool) :
    (recode D f g).expand s = D.expand (rename f g s) := by
  simp only [Deck.expand,Chains.expand,rename,List.flatMap_map,
    funext (recode_read D f g false),funext (recode_read D f g true)]

theorem reassign (M : Kit) (v : Valid s) (e : Equivalent s t) (h : Fits s L X) :
    ∃ Y, Fits t L Y ∧ Equivalent (Cuts.expand M s X) (Cuts.expand M t Y) := by
  have vt := e.valid v
  obtain ⟨f,g,inj,sur,rfl⟩ := e
  let inv := fun i => Classical.choose (sur i)
  have right (i) : f (inv i) = i := Classical.choose_spec (sur i)
  have left (i) : inv (f i) = i := inj _ _ (right _)
  let Y : Lists := fun i => orient (g (inv i)) (X (inv i))
  have top : names (rename f g s).1 = (names s.1).map f := by
    simp [names,rename,paint,List.map_map,Function.comp_def]
  have domain' : domain (names (rename f g s).1) Y := by
    intro i hi
    have miss : inv i ∉ names s.1 :=
      fun m => hi (top.symm ▸ List.mem_map.mpr ⟨_,m,right _⟩)
    simp [Y,h.1.1 _ miss,orient,Signed.bar]
  have ys (i : Nat) : Y (f i) = orient (g i) (X i) := by simp [Y,left]
  have perm : (ids (names (rename f g s).1) Y).Perm (ids (names s.1) X) := by
    rw [top]
    generalize names s.1 = ns
    induction ns with
    | nil => exact .rfl
    | cons i ns ih =>
      simp only [ids,List.map_cons,List.flatMap_cons,List.map_append,ys]
      apply List.Perm.append _ ih
      cases g i
      · exact .rfl
      · simp [orient,Signed.bar,List.map_map,Function.comp_def]
  have clean : Clean (names (rename f g s).1) Y := ⟨domain',perm.symm.nodup h.1.2⟩
  let D := deck Y M.top M.bottom
  have valid : Valid (D.expand (rename f g s)) := D.valid vt
    (Unique.disjoint M.top M.bottom clean.2 vt.1)
  rw [←recode_eq] at valid
  refine ⟨Y,⟨clean,perm.trans h.2⟩,?_⟩
  change Equivalent ((deck X M.top M.bottom).expand s) (D.expand (rename f g s))
  rw [←recode_eq]
  apply Deck.equiv v (Unique.disjoint M.top M.bottom h.1.2 v.1)
    (Deck.disjoint_of_expanded _ valid)
  intro b x _
  rw [recode_read]
  unfold D
  rw [words,words]
  simp only [paint,ys]
  cases g x.name <;> cases x.sign <;> simp [orient]

theorem expand_to (M : Kit) (v : Valid s) (c : Cost k s t) (h : Fits s L X) :
    ∃ Y, Fits t L Y ∧ Cost k (Cuts.expand M s X) (Cuts.expand M t Y) := by
  obtain ⟨_,u,p,e,le⟩ := c
  obtain ⟨Y,fit,eq⟩ := reassign M (p.valid v) e (h.perm (t := u) p.order.1)
  exact ⟨Y,fit,((transport M p v h.1).trans eq.cost).mono (by omega)⟩

theorem expand_from (M : Kit) (v : Valid s) (c : Cost k s t) (h : Fits t L Y) :
    ∃ X, Fits s L X ∧ Cost k (Cuts.expand M s X) (Cuts.expand M t Y) := by
  obtain ⟨_,u,p,e,le⟩ := c
  obtain ⟨X,fit,eq⟩ := reassign M (e.valid (p.valid v)) e.symm h
  have start := fit.perm (t := s) p.order.1.symm
  exact ⟨X,start,((transport M p v start.1).trans eq.symm.cost).mono (by omega)⟩

end Qwe.Rauzy.Near
