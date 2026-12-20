import Qwe.ChainsSplice
import Qwe.ChainsEquiv

/-! Canonical form after repeated contractions. Record the two gap
labels of every marker in a common direction. The corresponding
standard expansion differs only by a signed renaming. -/
namespace Qwe.Rauzy.Chains.Distribution.Kit

open Shuffle Merge

variable {s t : State} {M : Kit} {ids : List Nat}

private def pair (z : Link) := (z.top,z.bottom)
private def label (M : Kit) (p : Marker) := (directed M.top p,directed M.bottom p)
private def extra (A : Split) (i n : Nat) : List Nat := if n = A.y.name then [i] else []
private def prepend (A : Split) (p : Marker) (n : Nat) (d : Bool) : List Marker :=
  if n = A.y.name then [(p.1,if d then !p.2 else p.2)] else []

private theorem place (A : Split) (p : Marker) (up : A.x.gap = directed M.top p)
    (dn : A.h = directed M.bottom p) (n : Nat) (s : Bool) :
    (A.parts n s).map pair = (prepend A p n s).map (label M) ∧
    (prepend A p n s).map Prod.fst = extra A p.1 n := by
  by_cases e : n = A.y.name <;> cases s <;>
    simp [Split.parts,prepend,extra,e,pair,label,up,dn,directed_flip]

private theorem splice_labels (A : Split) (p : Marker) (up : A.x.gap = directed M.top p)
    (dn : A.h = directed M.bottom p) (z : Cell) (w : Links) (ms : List Marker)
    (same : w.map pair = ms.map (label M)) :
    ∃ ns : List Marker,
      (w.flatMap A.reroute ++ A.parts z.name z.sign).map pair = ns.map (label M) ∧
      (ns.map Prod.fst).Perm
        (((w.map Link.name ++ [z.name]).flatMap (extra A p.1)) ++ ms.map Prod.fst) := by
  induction w generalizing ms with
  | nil =>
    obtain rfl : ms = [] := List.map_eq_nil_iff.mp same.symm
    obtain ⟨a,b⟩ := place A p up dn z.name z.sign
    exact ⟨_,a,by simp [b]⟩
  | cons x w ih =>
    cases ms with
    | nil => contradiction
    | cons m ms =>
      obtain ⟨f,g⟩ := List.cons.inj same
      obtain ⟨ns,j,k⟩ := ih ms g
      obtain ⟨a,b⟩ := place A p up dn x.name x.sign
      refine ⟨prepend A p x.name x.sign ++ m::ns,?_,?_⟩
      · simp only [List.flatMap_cons,Split.reroute,List.append_assoc,List.singleton_append,
          List.map_append,List.map_cons] at j ⊢
        rw [a,← f,List.cons_append]
        exact congrArg (_ ++ ·) (congrArg (pair x :: ·) j)
      · simp only [List.map_append,List.map_cons,b,List.cons_append,List.flatMap_cons,
          List.append_assoc]
        exact ((List.Perm.cons m.1 k).trans List.perm_middle.symm).append_left _

private theorem gather (l r : Distribution) (D : Deck) (f : Nat → List Nat)
    (per : ∀ n, ((r n).map Prod.fst).Perm ((D.table n).flatMap f ++ (l n).map Prod.fst))
    (ns : List Nat) :
    ((ns.flatMap r).map Prod.fst).Perm
      ((ns.flatMap D.table).flatMap f ++ (ns.flatMap l).map Prod.fst) := by
  induction ns with
  | nil => exact .nil
  | cons i ns ih =>
    simp only [List.flatMap_cons,List.map_append,List.flatMap_append]
    apply ((per i).append ih).trans
    simp only [List.append_assoc]
    apply List.Perm.append_left
    rw [←List.append_assoc,←List.append_assoc]
    exact (List.perm_append_comm ..).append_right _

private theorem one (A : Split) (i : Nat) (ns : List Nat) (nd : ns.Nodup)
    (hit : A.y.name ∈ ns) : ns.flatMap (extra A i) = [i] := by
  obtain ⟨p,q,rfl⟩ := List.append_of_mem hit
  have no : ∀ l : List Nat, A.y.name ∉ l → l.flatMap (extra A i) = [] := by
    intro l h
    induction l with
    | nil => rfl
    | cons x xs ih =>
      simp only [List.mem_cons,not_or] at h
      rw [List.flatMap_cons,ih h.2]
      simp [extra,Ne.symm h.1]
  obtain ⟨_,dq,cross⟩ := List.nodup_append.mp nd
  have np : A.y.name ∉ p := fun h => cross _ h _ List.mem_cons_self rfl
  rw [List.flatMap_append,no p np,List.flatMap_cons,no q (List.nodup_cons.mp dq).1]
  simp [extra]

private theorem unmoved (s : State) :
    let D : Deck := ⟨fun _ => [],fun i => ⟨i,false,[]⟩⟩
    D.expand s = s := by
  let D : Deck := ⟨fun _ => [],fun i => ⟨i,false,[]⟩⟩
  have row (b : Bool) (r : Row) : r.flatMap (D.read b) = r := by
    induction r with
    | nil => rfl
    | cons x r ih =>
      have eq : D.read b x = [x] := by
        cases x with
        | mk n d g => cases d <;> rfl
      rw [List.flatMap_cons,eq,ih]; rfl
  exact Prod.ext (row false s.1) (row true s.2)

private theorem package (h : Rebuild M ids t s) :
    ∃ (D : Deck) (l : Distribution), D.expand t = s ∧ Matches l t.1 ids ∧
      ∀ n, (D.links n).map pair = (l n).map (label M) := by
  induction h with
  | nil s =>
    exact ⟨⟨fun _ => [],fun i => ⟨i,false,[]⟩⟩,fun _ => [],unmoved s,
      by simp [Matches],fun _ => rfl⟩
  | @cons ids u t i d x y g prior good hit up dn ih =>
    obtain ⟨D,l,rfl,perm,same⟩ := ih
    let A : Split := ⟨x,y,g⟩
    have one_at (n : Nat) :=
      splice_labels (M := M) A (i,d) up dn (D.last n) (D.links n) (l n) (same n)
    let r := fun n => Classical.choose (one_at n)
    have specs := fun n => Classical.choose_spec (one_at n)
    refine ⟨A.push D,r,A.push_expand D u,?_,fun n => (specs n).1⟩
    have each := gather l r D (extra A i) (fun n => (specs n).2) (names u.1)
    have eq := (D.reads false u.1).perm
    have small := one A i _ (eq.nodup good.1) (eq.mem_iff.mp hit)
    rw [small,List.singleton_append] at each
    exact each.trans (List.Perm.cons _ perm)

private theorem gaps_eq {D E : Deck} (x : Cell) (b : Bool)
    (eq : (D.links x.name).map pair = (E.links x.name).map pair) :
    Deck.readings (D.read b x) = Deck.readings (E.read b x) := by
  have proj := congrArg (List.map (fun p => if b then p.2 else p.1)) eq
  simp only [List.map_map,Function.comp_def,pair] at proj
  rw [Deck.read_gaps,Deck.read_gaps]
  simp only [proj]

theorem Rebuild.canonical (h : Rebuild M ids t s) (v : Valid t) (w : Valid s)
    (nd : ids.Nodup) :
    ∃ l : Distribution, Matches l t.1 ids ∧ (∀ i, i ∉ names t.1 → l i = []) ∧
      Equivalent ((deck l M.top M.bottom).expand t) s := by
  obtain ⟨D,l,rfl,same,code⟩ := package h
  let r : Distribution := fun n => if n ∈ names t.1 then l n else []
  have agree (ns : List Nat) (hs : ns ⊆ names t.1) : ns.flatMap r = ns.flatMap l := by
    induction ns with
    | nil => rfl
    | cons n ns ih =>
      rw [List.flatMap_cons,List.flatMap_cons,ih (fun _ m => hs (List.mem_cons_of_mem _ m))]
      simp [r,hs List.mem_cons_self]
  have ok : Matches r t.1 ids := by
    unfold Matches
    rw [agree _ (List.Subset.refl _)]
    exact same
  have un : Unique r t.1 := ok.symm.nodup nd
  refine ⟨r,ok,fun n e => by simp [r,e],Deck.equiv v (un.disjoint M.top M.bottom v.1)
    (D.disjoint_of_expanded w) ?_⟩
  intro b x mem
  have seen : x.name ∈ names t.1 := by
    rcases mem with a | a
    · exact List.mem_map.mpr ⟨x,a,rfl⟩
    · exact v.2.mem_iff.mpr (List.mem_map.mpr ⟨x,a,rfl⟩)
  apply gaps_eq
  rw [code]
  simp [deck,r,seen,List.map_map,Function.comp_def,pair,label,link]

end Qwe.Rauzy.Chains.Distribution.Kit
