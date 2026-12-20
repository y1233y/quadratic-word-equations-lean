import Qwe.PositiveRestore
import Qwe.PositivePick

/-! The pair to delete can be specified independently of the member
of a standard family. -/
namespace Qwe.Rauzy.Plain
variable {x y k p q i j l n : Nat} {u v w z a b c d r s t : Row} {m : Kind}

structure Reduced (m : Kind) (p q x : Nat) (u v w z : Row) : Prop where
  valid : Basic w z
  shape : Form p q w z
  perm : (cut x u).Perm w
  path : Walk 16 u v (m.up p x w) (m.down p x z)

theorem Reduced.missing (d : Reduced m p q x u v w z) : x ∉ w := by
  intro e
  have := d.perm.mem_iff.mpr e
  simp [cut] at this

theorem Reduced.len (d : Reduced m p q x u v w z) (h : Basic u v) (mx : x ∈ u) :
    w.length + 1 = u.length := by
  rw [←d.perm.length_eq,cut,←h.nodup.erase_eq_filter,List.length_erase_of_mem mx]
  have := List.length_pos_of_mem mx; omega

theorem Reduced.slots (d : Reduced m p q x u v w z) (h : Basic u v)
    (ix : i ≠ x) (jx : j ≠ x) :
    Slot u v (m.left p x i) (m.right x j) ↔ Slot w z i j :=
  (d.path.slot h).trans (m.slots d.valid d.shape d.missing ix jx)

theorem reduce_diag (h : Basic u v) (f : Form p q u v) (diag : Diagonal x u v) :
    Reduced .parallel p q x u v (cut x u) (cut x v) := by
  obtain ⟨a,b,rfl,rfl⟩ := f
  obtain ⟨xp,xq⟩ := diag.inner h
  exact ⟨h.cut x,⟨_,_,cut_form xp xq,cut_form xq xp⟩,.rfl,(align_diagonal diag h).mono
    (show 5 ≤ 16 by decide)⟩

theorem Basic.mid (h : Basic (p::(a ++ [q])) (q::(b ++ [p]))) : Basic a b := by
  have ha := (List.nodup_append.mp (List.nodup_cons.mp h.nodup).2).1
  have hb := (List.nodup_append.mp (List.nodup_cons.mp h.flip.nodup).2).1
  have mp := (List.nodup_cons.mp h.nodup).1
  have mq := (List.nodup_cons.mp h.flip.nodup).1
  have pa := (List.nodup_append.mp (List.nodup_cons.mp h.nodup).2).2.2
  have pb := (List.nodup_append.mp (List.nodup_cons.mp h.flip.nodup).2).2.2
  refine ⟨ha,(List.perm_ext_iff_of_nodup ha hb).mpr ?_⟩
  intro i
  have eq := h.perm.mem_iff (a := i)
  simp at eq mp mq
  by_cases ip : i = p
  · subst i; exact iff_of_false mp.1 (fun m => pb _ m _ List.mem_cons_self rfl)
  by_cases iq : i = q
  · subst i; exact iff_of_false (fun m => pa _ m _ List.mem_cons_self rfl) mq.1
  simpa [ip,iq] using eq

theorem after_append {i : Nat} (e : after x b = some i) (r : Row) :
    after x (b ++ r) = some i := by
  induction b with
  | nil => contradiction
  | cons j b ih =>
    rw [after] at e
    split at e
    next h =>
      obtain ⟨c,rfl⟩ := List.head?_eq_some_iff.mp e
      simp [after,h]
    next h => simp [after,h,ih e]

theorem reduce_pick (h : Basic u v) (f : Form p q u v) (clean : Clean u v)
    (n : ¬Exceptional u v) (slot : Slot u v p j) (mx : x ∈ u)
    (xp : x ≠ p) (xq : x ≠ q) (xj : x ≠ j) :
    ∃ w z, Reduced (.prescribed j) p q x u v w z := by
  obtain ⟨a,b,rfl,rfl⟩ := f
  have pattern : Pattern.Six a b :=
    Classical.byContradiction fun r => n (Pattern.Core.shape ⟨h,clean,r⟩)
  have mem : x ∈ a := by simpa [xp,xq] using mx
  obtain ⟨y,a,rfl⟩ := List.exists_cons_of_ne_nil (show a ≠ [] by intro e; subst a; contradiction)
  have xq' : q ≠ x := Ne.symm xq
  have free : after x b ≠ some y := by
    intro e
    have r : after x (q::(b ++ [p])) = some y :=
      by rw [after,ite_eq_right xq',after_append e]
    exact xj (after_unique h.flip.nodup r (slot.head h))
  obtain ⟨c,d,path⟩ := pick_first h.mid pattern mem free p q
  have h' := path.basic h
  have form : Form p q (p::x::(c ++ [q])) (q::(d ++ [p])) := ⟨x::c,d,rfl,rfl⟩
  have jf := ((path.slot h).mp slot).head h'
  have pf : after p (p::x::(c ++ [q])) = some x := by simp [after]
  refine ⟨_,_,h'.cut x,form.cut xp xq,path.perm.1.filter _,?_⟩
  simp only [Kind.up,Kind.down,cut_ins h'.nodup pf,cut_ins h'.flip.nodup jf]
  exact path

end Qwe.Rauzy.Plain
