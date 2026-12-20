import Qwe.Pack
import Qwe.SignedFinish

/-!
# Reattaching a renamed path (§5.2)

A relabelling of the active names restricts to a permutation of their
finite support. Balance implies that these names occur in neither the
gaps, the two untouched suffixes, nor the other equations. Thus this is
a single signed renaming of the entire system, with no change of H.
-/
namespace Qwe.Rauzy

open Signed

theorem count_pack_eq (i : Nat) (u : Row) :
    count i (pack u) = (names u).count i + count i (u.flatMap Cell.gap) := by
  induction u with
  | nil => rfl
  | cons c u ih =>
    change _ = (c.name :: names u).count i + _
    rw [List.count_cons, pack_cons, count_cons, count_append, ih, List.flatMap_cons, count_append]
    by_cases eq : c.name = i <;> simp [bit,eq] <;> omega

/-- The two designated copies exhaust the allowed occurrences. -/
theorem isolated {s : State} {m : Signed.Row × Signed.Row} {r : Signed.Sys}
    (v : Valid s) (bal : Signed.Balanced (unpack s m :: r)) (x : Nat) (hx : x ∈ names s.1) :
    Free x (s.1.flatMap Cell.gap) ∧ Free x (s.2.flatMap Cell.gap) ∧
    Free x m.1 ∧ Free x m.2 ∧ FreeSys x r := by
  have first := List.count_pos_iff.mpr hx
  have second := List.count_pos_iff.mpr (v.2.mem_iff.mp hx)
  have h := bal.bounds x
  simp only [unpack,L_cons,R_cons,count_append,count_pack_eq] at h
  refine ⟨(zero_iff_free _ _).mp ?_,(zero_iff_free _ _).mp ?_,
    (zero_iff_free _ _).mp ?_,(zero_iff_free _ _).mp ?_,free_of_zero ?_ ?_⟩ <;> omega

namespace Paint

def subst (ns : List Nat) (f : Nat → Nat) (d : Nat → Bool) : Signed.Substitution :=
  fun i => if i ∈ ns then [(.var (f i),d i)] else [(.var i,false)]

variable {ns : List Nat} {f : Nat → Nat} {d : Nat → Bool}

theorem restricted (inj : ∀ i j, f i = f j → i = j) (sur : ∀ j, ∃ i, f i = j)
    (closed : ns.Perm (ns.map f)) : Signed.IsRenaming (subst ns f d) := by
  have mem (i : Nat) : f i ∈ ns ↔ i ∈ ns := by
    constructor
    · intro hi
      obtain ⟨j,hj,e⟩ := List.mem_map.mp (closed.mem_iff.mp hi)
      exact inj _ _ e ▸ hj
    · intro hi
      exact closed.mem_iff.mpr (List.mem_map_of_mem hi)
  refine ⟨fun i => if i ∈ ns then f i else i,
          fun i => if i ∈ ns then d i else false,?_,?_,?_⟩
  · intro i j eq
    by_cases hi : i ∈ ns <;> by_cases hj : j ∈ ns <;> simp only [hi,hj,↓reduceIte] at eq
    · exact inj _ _ eq
    · exact absurd (eq ▸ (mem i).mpr hi) hj
    · exact absurd (eq.symm ▸ (mem j).mpr hj) hi
    · exact eq
  · intro j
    by_cases hj : j ∈ ns
    · obtain ⟨i,rfl⟩ := sur j
      exact ⟨i,ite_eq_left ((mem i).mp hj)⟩
    · exact ⟨j,ite_eq_right hj⟩
  · intro i
    by_cases h : i ∈ ns <;> simp [subst,h]

theorem fixed {u : Signed.Row} (h : ∀ i ∈ ns, Free i u) :
    replaceRow (subst ns f d) u = u := by
  induction u with
  | nil => rfl
  | cons a u ih =>
    rw [replace_cons,ih (fun i m t n => h i m t (List.mem_cons_of_mem _ n))]
    rcases a with ⟨i|i,b⟩
    · have no : i ∉ ns := fun mi => h i mi _ List.mem_cons_self rfl
      cases b <;> simp [subst,replaceToken,no,bar]
    · rfl

theorem fixedSys {r : Signed.Sys} (h : ∀ i ∈ ns, FreeSys i r) :
    replaceSys (subst ns f d) r = r := by
  induction r with
  | nil => rfl
  | cons e r ih =>
    rw [replaceSys_cons,ih (fun i m a n => h i m a (List.mem_cons_of_mem _ n)),
      fixed (fun i m => (h i m e List.mem_cons_self).1),
      fixed (fun i m => (h i m e List.mem_cons_self).2)]

theorem packed (u : Row) (sub : names u ⊆ ns)
    (gaps : ∀ i ∈ ns, Free i (u.flatMap Cell.gap)) :
    replaceRow (subst ns f d) (pack u) = pack (u.map (paint f d)) := by
  induction u with
  | nil => rfl
  | cons a u ih =>
    have head : a.name ∈ ns := sub List.mem_cons_self
    have term : replaceToken (subst ns f d) (.var a.name,a.sign) =
        [(.var (f a.name),a.sign != d a.name)] := by
      cases hs : a.sign <;> cases hd : d a.name <;> simp [subst,head,hd,replaceToken,bar]
    have g : ∀ i ∈ ns, Free i a.gap := fun i m t n => gaps _ m _ (List.mem_append_left _ n)
    have tail : ∀ i ∈ ns, Free i (u.flatMap Cell.gap) :=
      fun i m t n => gaps _ m _ (List.mem_append_right _ n)
    rw [pack_cons,replace_cons,term,replace_append,fixed g,
        ih (fun _ m => sub (List.mem_cons_of_mem _ m)) tail,List.map_cons,pack_cons]
    rfl

end Paint

theorem Equivalent.derive {s t : State} {m : Signed.Row × Signed.Row} {r : Signed.Sys}
    (h : Equivalent s t) (v : Valid s) (w : (names s.1).Perm (names t.1))
    (bal : Signed.Balanced (unpack s m :: r)) :
    Signed.Derivation (unpack s m :: r) (unpack t m :: r) 0 := by
  obtain ⟨f,d,inj,sur,rfl⟩ := h
  have closed : (names s.1).Perm ((names s.1).map f) := by
    simpa only [names,rename,List.map_map,Function.comp_def,paint] using w
  have iso := isolated v bal
  apply Signed.Derivation.rename (Paint.subst (names s.1) f d) (Paint.restricted inj sur closed)
  simp only [replaceSys_cons,unpack,replace_append]
  rw [Paint.fixedSys (fun i h => (iso i h).2.2.2.2),
    Paint.fixed (fun i h => (iso i h).2.2.1),Paint.fixed (fun i h => (iso i h).2.2.2.1),
    Paint.packed s.1 (List.Subset.refl _) (fun i h => (iso i h).1),
    Paint.packed s.2 (fun _ m => v.2.mem_iff.mpr m) (fun i h => (iso i h).2.1)]
  exact .refl _

end Qwe.Rauzy
