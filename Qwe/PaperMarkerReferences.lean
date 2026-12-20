import Qwe.NearRelabel

/-! Lemma 36 with arbitrary reference signs on the contracted
variables. Both assignments are compared in traversal order, with
their actual signed marker directions. -/
namespace Qwe.Rauzy.Near
open Marked Markers Chains Chains.Distribution Shuffle

def reading (s : State) (X : Lists) : Lists :=
  fun i => orient (signAt s.1 i) (X i)

variable {s : State} {X Y : Lists}

private theorem normalized (M : Kit) (pr : Proper s) (clean : Clean (names s.1) X) :
    Clean (names s.1) (reading s X) ∧ mass (names s.1) (reading s X) = mass (names s.1) X ∧
    Equivalent (Cuts.expand M s X) (Cuts.expand M (rename id (signAt s.1) s) (reading s X)) := by
  let d := signAt s.1
  let Y := reading s X
  have perm (l : List Nat) : (ids l Y).Perm (ids l X) := by
    induction l with
    | nil => exact .rfl
    | cons i l ih =>
      simp only [ids,List.flatMap_cons,List.map_append]
      apply List.Perm.append _ ih
      cases f : signAt s.1 i <;> simp [Y,reading,f,orient,Signed.bar,List.map_map,Function.comp_def]
  have ok : Clean (names s.1) Y := by
    refine ⟨fun i m => ?_,(perm _).symm.nodup clean.2⟩
    simp [Y,reading,clean.1 i m,orient,Signed.bar]
  refine ⟨ok,by simpa [mass,ids,Y] using (perm (names s.1)).length_eq,?_⟩
  let D := deck Y M.top M.bottom
  have eq : names (rename id d s).1 = names s.1 := by simp [rename,names_paint]
  have vt := pr.1.rename (f := id) (fun _ _ h => h) d
  have valid : Valid (D.expand (rename id d s)) := D.valid vt
    (Unique.disjoint M.top M.bottom (lists := Y) (by unfold Unique; rw [eq]; exact ok.2) vt.1)
  rw [←recode_eq] at valid
  change Equivalent ((deck X M.top M.bottom).expand s) (D.expand (rename id d s))
  rw [←recode_eq]
  apply Deck.equiv pr.1 (Unique.disjoint M.top M.bottom clean.2 pr.1.1)
    (Deck.disjoint_of_expanded _ valid)
  intro b x _
  rw [recode_read]
  unfold D
  rw [words,words]
  simp only [paint,id,Y,reading,d]
  cases signAt s.1 x.name <;> cases x.sign <;> simp [orient]

/-- At either end the chosen representative differs from the given
expansion only by the names and reference directions of its variables. -/
theorem lemma36_all (M : Kit) (pr : Proper s) (pos : AllPos s)
    (std : ∃ x y z u v, s = (x::u,(y::v) ++ [z]) ∧ z.name = x.name)
    (clean : Clean (names s.1) X) (target : Clean (names s.1) Y)
    (same : ((names s.1).flatMap (reading s X)).Perm ((names s.1).flatMap (reading s Y))) :
    ∃ u as t, Equivalent (Cuts.expand M s X) u ∧ Path u as t ∧
      Equivalent t (Cuts.expand M s Y) ∧ OnlyS as ∧ runs as ≤ 268 * mass (names s.1) X := by
  let d := signAt s.1
  let r := rename id d s
  have eq : Equivalent s r := ⟨id,d,fun _ _ e => e,fun i => ⟨i,rfl⟩,rfl⟩
  have n : names r.1 = names s.1 := by simp [r,rename,names_paint]
  have a : ForwardRow r.1 := by
    intro x hx
    obtain ⟨y,m,rfl⟩ := List.mem_map.mp hx
    simp [paint,d,signAt_mem pr.1.1 m]
  have b : ForwardRow r.2 := by
    intro x hx
    obtain ⟨y,m,rfl⟩ := List.mem_map.mp hx
    have h := pos y.name (pr.1.2.mem_iff.mpr (List.mem_map_of_mem m))
    simp [paint,d,h,signAt_mem (pr.1.2.nodup pr.1.1) m]
  have form : ∃ x y z u v, r = (x::u,(y::v) ++ [z]) ∧ z.name = x.name := by
    obtain ⟨x,y,z,u,v,e,g⟩ := std
    exact ⟨paint id d x,paint id d y,paint id d z,u.map (paint id d),v.map (paint id d),
      by unfold r; rw [e]; simp [rename],g⟩
  obtain ⟨c,l,one⟩ := normalized M pr clean
  obtain ⟨h,_,two⟩ := normalized M pr target
  obtain ⟨as,t,p,endpt,only,le⟩ := lemma36 M (eq.proper pr) a b form
    (X := reading s X) (Y := reading s Y) (n.symm ▸ c) (n.symm ▸ h) (by rw [n]; exact same)
  exact ⟨_,_,_,one,p,endpt.trans two.symm,only,by rwa [n,l] at le⟩
end Qwe.Rauzy.Near
