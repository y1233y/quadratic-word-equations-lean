import Qwe.PaperOrderCode
import Qwe.PromoteEmb

/-! A full order embedding is just a signed renaming. -/
namespace Qwe.Rauzy.Promote
open Select
variable {s t : State} {f : Nat → Nat}

theorem ordered_map {l r : List Nat} (nd : l.Nodup) (m : r.Nodup)
    (cover : ∀ i, i ∈ r ↔ ∃ x ∈ l, f x = i)
    (order : ∀ i ∈ l, ∀ j ∈ l, l.idxOf i < l.idxOf j → r.idxOf (f i) < r.idxOf (f j)) :
    r = l.map f := by
  have p : r.Pairwise (fun i j => r.idxOf i < r.idxOf j) := by
    rw [List.pairwise_iff_getElem]
    intro i j hi hj h
    rwa [m.idxOf_getElem _ hi,m.idxOf_getElem _ hj]
  have q : (l.map f).Pairwise (fun i j => r.idxOf i < r.idxOf j) := by
    rw [List.pairwise_map,List.pairwise_iff_getElem]
    intro i j hi hj h
    apply order _ (List.getElem_mem hi) _ (List.getElem_mem hj)
    rwa [nd.idxOf_getElem _ hi,nd.idxOf_getElem _ hj]
  have n : (l.map f).Nodup := q.imp (by intro a b h eq; subst b; omega)
  apply List.Perm.eq_of_pairwise (fun x y _ _ a b => by omega) p q
  exact (List.perm_ext_iff_of_nodup m n).mpr fun i => (cover i).trans List.mem_map.symm

theorem same_rows (v : Proper s) (w : Proper t)
    (top : names t.1 = (names s.1).map f) (bot : names t.2 = (names s.2).map f)
    (sign : ∀ i, Mem s i → (Select.Neg t (f i) ↔ Select.Neg s i)) : Bare s t := by
  have codeeq : Near.code t (names t.1) (names t.2) = Near.code s (names s.1) (names s.2) := by
    unfold Near.code
    rw [bot,List.map_map]
    apply List.map_congr_left
    intro i h
    have hi := v.1.2.mem_iff.mpr h
    have pos := List.idxOf_lt_length_of_mem hi
    have at_i : U t (f i) = U s i := by
      have b : (names s.1).idxOf i < (names t.1).length := by simpa [top]
      have hit : (names t.1)[(names s.1).idxOf i] = f i := by
        simp [top,List.getElem_idxOf]
      have z := w.1.1.idxOf_getElem _ b
      rw [hit] at z
      exact z
    have sn := Bool.eq_iff_iff.mpr (sign _ hi : Negative.negative (forget t) (f i) = true ↔ Negative.negative (forget s) i = true)
    unfold U at at_i
    simp only [Function.comp_apply,at_i,sn]
  have first := Near.represented (s := s) v.1 rfl rfl (fun _ _ => Iff.rfl)
  have last := Near.represented (s := t) w.1 rfl rfl (fun _ _ => Iff.rfl)
  rw [codeeq] at last
  exact Equivalent.trans (Equivalent.symm first) last

theorem Emb.bare_of_length (e : Emb s t f) (v : Proper s) (w : Proper t)
    (eq : s.1.length = t.1.length) : Bare s t := by
  have maps : ((names s.1).map f).Perm (names t.1) := by
    apply Finite.perm_subset
    · exact List.Pairwise.map _ (fun _ _ ne eq => ne (e.inj _ _ eq)) v.1.1
    · intro j h
      obtain ⟨i,hi,rfl⟩ := List.mem_map.mp h
      exact e.mem hi
    · simpa [names] using eq
  have bot := ((v.1.2.map f).symm.trans maps).trans w.1.2
  apply same_rows (f := f) v w
  · exact ordered_map v.1.1 w.1.1 (fun _ => maps.mem_iff.symm.trans List.mem_map)
      (fun _ x _ y => (e.u x y).mpr)
  · exact ordered_map (v.1.2.nodup v.1.1) (w.1.2.nodup w.1.1)
      (fun _ => bot.mem_iff.symm.trans List.mem_map)
      (fun _ x _ y => (e.v (v.1.2.mem_iff.mpr x) (v.1.2.mem_iff.mpr y)).mpr)
  exact fun _ m => e.neg m

end Qwe.Rauzy.Promote
