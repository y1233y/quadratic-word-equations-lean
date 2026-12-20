import Qwe.NearRelabel
import Qwe.NearCount
import Qwe.SevenBlank
import Qwe.EquivalentExpand

/-! §14.4. A projection survives expansion into private chains. In the
two head chains we must select their first *read* cells. The other
chains admit any representative, independently of their orientation. -/
namespace Qwe.Rauzy.Near.Inverse
open Marked Chains Chains.Distribution Markers
variable {s t : State} {M : Kit} {L : List Nat} {A : Lists}
  {x y : Cell} {u : Row} {b : Bool} {D : Deck}

private theorem signs (m : y ∈ (deck A M.top M.bottom).read b x) :
    y.sign = x.sign := by
  have h : (y.name,y.sign) ∈ Deck.pins ((deck A M.top M.bottom).read b x) :=
    List.mem_map.mpr ⟨_,m,rfl⟩
  rw [Deck.read_pins] at h
  cases e : x.sign <;>
    simp [e,deck,link,Signed.bar,List.map_map,Function.comp_def] at h <;> grind

private theorem rowStart (p : Plus.Ready (fun _ => true) u) (D : Deck) (b : Bool) :
    ∃ y t, u.flatMap (D.read b) = y :: t ∧ y.name ∈ D.table ((names u).headD 0) := by
  obtain ⟨x,w,rfl,_⟩ := p
  have perm := D.reads b (x :: w) x List.mem_cons_self
  cases e : D.read b x with
  | nil =>
    rw [e,names,List.map_nil] at perm
    have := perm.length_eq
    simp [Deck.table] at this
  | cons y t =>
    rw [e] at perm
    exact ⟨y,_,by rw [List.flatMap_cons,e]; rfl,
      perm.mem_iff.mp (List.mem_cons_self ..)⟩

private theorem one (nd : (names u).Nodup) {k : Nat → Bool} {i : Nat}
    (h : ∀ y ∈ u, k y.name = true ↔ y.name = i) (m : i ∈ names u)
    (sign : ∀ y ∈ u, y.sign = b) :
    (u.filter fun y => k y.name).map blankCell = [⟨i,b,[]⟩] := by
  let l := u.filter fun y => k y.name
  have unique := nd.sublist ((List.filter_sublist (p := fun y : Cell => k y.name)
    (l := u)).map Cell.name)
  have same : ∀ y ∈ l, y.name = i ∧ y.sign = b := by
    intro y hy
    obtain ⟨mem,hit⟩ := List.mem_filter.mp hy
    exact ⟨(h _ mem).mp hit,sign _ mem⟩
  have has : i ∈ names l := by
    obtain ⟨y,a,rfl⟩ := List.mem_map.mp m
    exact List.mem_map.mpr ⟨y,List.mem_filter.mpr ⟨a,(h y a).mpr rfl⟩,rfl⟩
  change (names l).Nodup at unique
  change l.map blankCell = _
  clear_value l
  cases l with
  | nil => contradiction
  | cons a r =>
    obtain ⟨e,f⟩ := same a List.mem_cons_self
    cases r with
    | nil => simp [blankCell,e,f]
    | cons c t =>
      have eq := (same c (by simp)).1
      simp [names,e,eq] at unique

private theorem block_nd {l : List Nat} {i : Nat} (p : Private D.table l)
    (m : i ∈ l) (x : Cell) (e : x.name = i) :
    (names (D.read b x)).Nodup := by
  apply (D.reads b [x] x List.mem_cons_self).symm.nodup
  rw [e]
  obtain ⟨a,c,rfl⟩ := List.append_of_mem m
  have nd := p.unique
  rw [List.flatMap_append,List.flatMap_cons,List.nodup_append] at nd
  exact (List.nodup_append.mp nd.2.1).1

private theorem section_of_chains (v : Proper s) (D : Deck) :
    ∃ f : Nat → Nat, (∀ i, f i ∈ D.table i) ∧
      ∀ k, Plus.Ready k s.1 → Plus.Ready k s.2 →
        let r := fun j => decide (j ∈ ((names s.1).filter k).map f)
        Plus.Ready r (D.expand s).1 ∧ Plus.Ready r (D.expand s).2 := by
  obtain ⟨x,u,hx,_⟩ := show Plus.Ready (fun _ => true) s.1 by
    cases e : s.1 with
    | nil => have ⟨_,_,p,_⟩ := Select.heads v; simp [e,names] at p
    | cons => exact ⟨_,_,rfl,rfl⟩
  obtain ⟨y,t,hy,_⟩ := show Plus.Ready (fun _ => true) s.2 by
    cases e : s.2 with
    | nil => have ⟨_,_,_,p,_⟩ := Select.heads v; simp [e,names] at p
    | cons => exact ⟨_,_,rfl,rfl⟩
  obtain ⟨a,l,up,ma⟩ := rowStart ⟨_,_,hx,rfl⟩ D false
  obtain ⟨c,w,dn,mc⟩ := rowStart ⟨_,_,hy,rfl⟩ D true
  let f i := if i = Select.X s then a.name else if i = Select.Y s then c.name else (D.last i).name
  refine ⟨f,fun i => ?_,?_⟩
  · unfold f
    split
    · subst i; exact ma
    split
    · subst i; exact mc
    simp [Deck.table]
  intro k p q
  have chosen {r : Row} (h : Plus.Ready k r) :
      (names r).headD 0 ∈ (names r).filter k := by
    obtain ⟨_,_,rfl,e⟩ := h
    simp [names,e]
  have left : f (Select.X s) = a.name := by simp [f]
  have right : f (Select.Y s) = c.name := by simp [f,(Select.xy v).symm]
  refine ⟨⟨a,l,up,decide_eq_true ?_⟩,⟨c,w,dn,decide_eq_true ?_⟩⟩
  · exact List.mem_map.mpr ⟨_,chosen p,left⟩
  · exact List.mem_map.mpr ⟨_,List.mem_filter.mpr
      ⟨v.1.2.mem_iff.mpr (List.mem_filter.mp (chosen q)).1,(List.mem_filter.mp (chosen q)).2⟩,right⟩

/-- Selection commutes with expansion after blanking the gap words. -/
theorem project (v : Proper s) (h : Fits s L A) (M : Kit) (p : Projects s t) :
    ∃ w, Projects (Cuts.expand M s A) w ∧ Bare t w := by
  let D := deck A M.top M.bottom
  have dis := Unique.disjoint M.top M.bottom h.1.2 v.1.1
  have pr := (D.model (s := s) dis).privateNames
  obtain ⟨k,_,up,dn,m⟩ := p
  obtain ⟨f,rep,start⟩ := section_of_chains v D
  let r := fun j => decide (j ∈ ((names s.1).filter k).map f)
  obtain ⟨a,c⟩ := start k up dn
  obtain ⟨w,d,pw⟩ := Projection.project r (D.valid v.1 dis) (D.distinct v.1 v.2.1 dis) a c
  refine ⟨w,⟨r,d,a,c,pw⟩,?_⟩
  have row (b : Bool) (u : Row) (sub : names u ⊆ names s.1) :
      (((u.flatMap (D.read b)).filter fun x => r x.name).map blankCell) =
        ((u.filter fun x => k x.name).map blankCell).map (paint f (fun _ => false)) := by
    induction u with
    | nil => rfl
    | cons x z ih =>
      have ix : x.name ∈ names s.1 := sub List.mem_cons_self
      have tail := ih (fun _ hh => sub (List.mem_cons_of_mem _ hh))
      have mem {y : Cell} (my : y ∈ D.read b x) : y.name ∈ D.table x.name :=
        (D.reads b [x] x List.mem_cons_self).mem_iff.mp (List.mem_map_of_mem my)
      have sel (y : Cell) (my : y ∈ D.read b x) : r y.name = true ↔
          k x.name = true ∧ y.name = f x.name := by
        simp only [r,decide_eq_true_eq,List.mem_map,List.mem_filter]
        constructor
        · rintro ⟨i,⟨hi,yes⟩,e⟩
          have eq := pr.separate hi ix (rep i) (e.symm ▸ mem my)
          subst i
          exact ⟨yes,e.symm⟩
        · rintro ⟨hk,he⟩
          exact ⟨_,⟨ix,hk⟩,he.symm⟩
      rw [List.flatMap_cons,List.filter_append,List.map_append,tail,List.filter_cons]
      split
      next hk =>
        have step := one (b := x.sign) (k := r) (block_nd (b := b) pr ix x rfl)
          (fun y my => by rw [sel y my,and_iff_right hk])
          ((D.reads b [x] x List.mem_cons_self).mem_iff.mpr (rep x.name))
          (fun _ my => signs (M := M) my)
        rw [step]
        simp [paint,blankCell]
      next hk =>
        have no : (D.read b x).filter (fun y => r y.name) = [] :=
          List.filter_eq_nil_iff.mpr (fun y my => by simp [(sel y my),hk])
        rw [no]; rfl
  have eq : rename f (fun _ => false) (blank t) = blank w := by
    rw [←pw.blank_restrict,←m.blank_restrict]
    exact Prod.ext (row false _ (fun _ h => h)).symm
      (row true _ (fun _ h => v.1.2.mem_iff.mpr h)).symm
  rw [Bare,←eq]
  exact Lift.local_equiv ((blank_valid _).mpr m.valid) (by rw [eq]; exact (blank_valid _).mpr pw.valid)

/-- Both the outward visit and the return on seven names can be
replayed on the new projection, including the signed renaming. -/
theorem seven_expansion (v : Proper s) (h : Fits s L A) (M : Kit) (q : seven s) :
    Proper (Cuts.expand M s A) ∧ seven (Cuts.expand M s A) := by
  obtain ⟨ok,di,ir,_⟩ := expansion M.top M.bottom v.1 v.2.1 (lists := A) h.1.2
  refine ⟨⟨ok,di,ir.mpr v.2.2⟩,?_⟩
  obtain ⟨z,w,u,_,_,p,len,go,q,back,close⟩ := q
  obtain ⟨z',pz,eq⟩ := project v h M p
  obtain ⟨_,_,_,_,mz⟩ := p
  obtain ⟨r,d,hr,hd,nz⟩ := pz
  obtain ⟨w',_,go',_,eqw⟩ := Round.replay go mz.valid nz.valid eq
  obtain ⟨u',_,back',_,equ⟩ := Round.replay back q.1.1 (go'.valid nz.valid) eqw
  have size : z'.1.length = 7 := by
    have l := Equivalent.length eq
    simpa [blank,len] using l.symm
  exact ⟨z',w',u',_,_,⟨r,d,hr,hd,nz⟩,size,go',q.of_bare eqw,back',
    Equivalent.trans (Equivalent.symm eq) (Equivalent.trans close equ)⟩

/-- Exclusion on the contracted diagram, with the marker lists
prescribed at the end, not the beginning, of the hypothetical path. -/
theorem excluded {a b K : Nat} (le : a ≤ b) (budget : a + 1 + K ≤ b)
    (v : Proper s) (h : Fits s L A) (M : Kit) (p : Proper t)
    (back : Cost (1 + K * t.1.length) (Cuts.expand M s A) t)
    (avoid : ¬(geometry a b le).Yplus t) : ¬(geometry a b le).Y s := by
  rintro ⟨z,vz,sevenZ,trip⟩
  change Cost (a*s.1.length) z s at trip
  obtain ⟨B,hB,lift⟩ := expand_from M vz.1 trip h
  obtain ⟨ok,sevenB⟩ := seven_expansion vz hB M sevenZ
  have len : s.1.length ≤ t.1.length := by
    rw [←length back]
    exact Nat.le_trans (Nat.le_add_right _ _) (Nat.le_of_eq
      (expansion M.top M.bottom v.1 v.2.1 (lists := A) h.1.2).2.2.2.symm)
  apply avoid
  refine ⟨_,ok,sevenB,(lift.trans back).mono ?_⟩
  change _ ≤ b * t.1.length
  have p1 := positive p
  have p2 := Nat.mul_le_mul_left a len
  have p3 := Nat.mul_le_mul_right t.1.length budget
  rw [Nat.add_mul,Nat.add_mul,Nat.one_mul] at p3
  omega

end Qwe.Rauzy.Near.Inverse
